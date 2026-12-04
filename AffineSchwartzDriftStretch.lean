import AffineSobolevDriftWorkBound
import AffineMatrixLpLift

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The matrix unit taking input coordinate `i` to output coordinate `j`. -/
noncomputable def affineDriftMatrixUnit (i j : Fin 3) : C³ →L[ℂ] C³ :=
  (EuclideanSpace.proj i : C³ →L[ℂ] ℂ).smulRight (EuclideanSpace.basisFun (Fin 3) ℂ j)

theorem norm_affineDriftMatrixUnit_le_one (i j : Fin 3) : ‖affineDriftMatrixUnit i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖z i • EuclideanSpace.basisFun (Fin 3) ℂ j‖ ≤ 1 * ‖z‖
  rw [norm_smul, (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one, mul_one, one_mul]
  exact PiLp.norm_apply_le z i

/-- Multiplication by the Jacobian of a Schwartz drift, with the input
    coordinate contracted against the derivative index. -/
noncomputable def schwartzDriftGradientStretch (ρ : Fin 3 → 𝓢(V, ℝ)) : Packet →L[ℝ] Packet :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (schwartzRealL2Multiplier (∂ₛ (e i) (ρ j))).comp (affineMatrixLpLift (affineDriftMatrixUnit i j))

set_option maxHeartbeats 5000000 in
/-- A componentwise Jacobian bound controls the physical L² stretch. -/
theorem norm_schwartzDriftGradientStretch_le
    (ρ : Fin 3 → 𝓢(V, ℝ)) {D : ℝ} (hD : 0 ≤ D)
    (hgrad : ∀ i j : Fin 3, ∀ y, |(∂ₛ (e i) (ρ j)) y| ≤ D)
    (u : Packet) : ‖schwartzDriftGradientStretch ρ u‖ ≤ (9 * D) * ‖u‖ := by
  have hunit (i j : Fin 3) : ‖affineMatrixLpLift (affineDriftMatrixUnit i j) u‖ ≤ ‖u‖ := by
    change ‖(affineDriftMatrixUnit i j).compLpL 2 (volume : Measure V) u‖ ≤ ‖u‖
    have h := ((affineDriftMatrixUnit i j).compLpL 2 (volume : Measure V)).le_of_opNorm_le
      ((affineDriftMatrixUnit i j).norm_compLpL_le.trans (norm_affineDriftMatrixUnit_le_one i j)) u
    simpa only [one_mul] using h
  have hterm (i j : Fin 3) :
      ‖schwartzRealL2Multiplier (∂ₛ (e i) (ρ j)) (affineMatrixLpLift (affineDriftMatrixUnit i j) u)‖ ≤
        D * ‖u‖ :=
    (norm_schwartzRealL2Multiplier_le_of_bound _ hD (hgrad i j) _).trans
      (mul_le_mul_of_nonneg_left (hunit i j) hD)
  calc
    ‖schwartzDriftGradientStretch ρ u‖ =
        ‖∑ i : Fin 3, ∑ j : Fin 3,
          schwartzRealL2Multiplier (∂ₛ (e i) (ρ j)) (affineMatrixLpLift (affineDriftMatrixUnit i j) u)‖ := by
      simp only [schwartzDriftGradientStretch, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          ‖schwartzRealL2Multiplier (∂ₛ (e i) (ρ j)) (affineMatrixLpLift (affineDriftMatrixUnit i j) u)‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, D * ‖u‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Smooth time dependence of the drift yields norm-continuous Jacobian
    multiplication on physical packets. -/
theorem continuousOn_schwartzDriftGradientStretch {X : Type*} [TopologicalSpace X]
    {J : Set X} (ρ : X → Fin 3 → 𝓢(V, ℝ)) (hρ : ContinuousOn ρ J) :
    ContinuousOn (fun t => schwartzDriftGradientStretch (ρ t)) J := by
  unfold schwartzDriftGradientStretch
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  have hder := (LineDeriv.lineDerivOpCLM ℝ (𝓢(V, ℝ)) (e i)).continuous.comp_continuousOn
    ((continuous_apply j).comp_continuousOn hρ)
  exact ((continuous_schwartzRealL2Multiplier continuous_id).comp_continuousOn hder).clm_comp continuousOn_const

end NavierStokes
