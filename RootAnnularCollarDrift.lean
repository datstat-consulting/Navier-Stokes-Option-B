import AffineAnnularPacketDensity
import AffineBandGeneratorBounds

open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- The projected affine commutator with the complementary cutoff. -/
noncomputable def rootProjectedAffineAnnularComm
    (p : 𝓢(V, ℂ)) (B : V →L[ℝ] V) : Packet →L[ℝ] Packet :=
  (affineAnnularVelocityRealCLM p).comp
    (affineAnnularVelocityRealCLM (schwartzAffineAnnularTransportSymbol B p))

theorem norm_rootProjectedAffineAnnularComm_le
    (p : 𝓢(V, ℂ)) (B : V →L[ℝ] V) :
    ‖rootProjectedAffineAnnularComm p B‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 p * SchwartzMap.seminorm ℂ 1 1 p) * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have h := norm_affineAnnularProjectedTransportCommutator_le p B w
  rwa [ContinuousLinearMap.adjoint.norm_map] at h

private theorem affineAnnularVelocityRealCLM_sub_symbol (p q : 𝓢(V, ℂ)) :
    affineAnnularVelocityRealCLM (p - q) = affineAnnularVelocityRealCLM p - affineAnnularVelocityRealCLM q := by
  apply ContinuousLinearMap.ext
  intro u
  let F := Lp.fourierTransformₗᵢ V C³
  let z : Packet := F u
  have hF (r : 𝓢(V, ℂ)) : F (affineAnnularVelocityRealCLM r u) = schwartzCutoffL2 r z :=
    F.apply_symm_apply _
  apply F.injective
  change F (affineAnnularVelocityRealCLM (p - q) u) =
    F (affineAnnularVelocityRealCLM p u - affineAnnularVelocityRealCLM q u)
  rw [map_sub, hF, hF, hF]
  apply Lp.ext
  filter_upwards [coeFn_schwartzCutoffL2 (p - q) z, coeFn_schwartzCutoffL2 p z,
    coeFn_schwartzCutoffL2 q z, Lp.coeFn_sub (schwartzCutoffL2 p z) (schwartzCutoffL2 q z)]
    with ξ hpq hp hq hsub
  change schwartzCutoffL2 (p - q) z ξ = (schwartzCutoffL2 p z - schwartzCutoffL2 q z) ξ
  rw [hpq, hsub, Pi.sub_apply, hp, hq, SchwartzMap.sub_apply, sub_smul]

private theorem rootProjectedAffineAnnularComm_sub
    (p : 𝓢(V, ℂ)) (B C : V →L[ℝ] V) :
    rootProjectedAffineAnnularComm p (B - C) =
      rootProjectedAffineAnnularComm p B - rootProjectedAffineAnnularComm p C := by
  have hSymbol : schwartzAffineAnnularTransportSymbol (B - C) p =
      schwartzAffineAnnularTransportSymbol B p - schwartzAffineAnnularTransportSymbol C p := by
    apply SchwartzMap.ext
    intro ξ
    simp only [SchwartzMap.sub_apply, schwartzAffineAnnularTransportSymbol_apply, map_sub,
      ContinuousLinearMap.sub_apply]
  unfold rootProjectedAffineAnnularComm
  rw [hSymbol, affineAnnularVelocityRealCLM_sub_symbol]
  exact ContinuousLinearMap.comp_sub _ _ _

/-- The affine matrix can vary measurably in the physical L² force. -/
theorem continuous_rootProjectedAffineAnnularComm (p : 𝓢(V, ℂ)) :
    Continuous (fun B : V →L[ℝ] V => rootProjectedAffineAnnularComm p B) := by
  let C : NNReal := ⟨SchwartzMap.seminorm ℂ 0 0 p * SchwartzMap.seminorm ℂ 1 1 p, by positivity⟩
  have hLip : LipschitzWith C (fun B : V →L[ℝ] V => rootProjectedAffineAnnularComm p B) := by
    refine LipschitzWith.of_dist_le_mul fun B B' => ?_
    rw [dist_eq_norm, dist_eq_norm, ← rootProjectedAffineAnnularComm_sub]
    exact norm_rootProjectedAffineAnnularComm_le p (B - B')
  exact hLip.continuous

/-- The companion nonaffine commutator acts on the order-one
    coordinate. Both occurrences of the cutoff are the same symbol,
    acting in the corresponding physical and weighted spaces. -/
noncomputable def rootProjectedNonaffineAnnularComm
    (p : 𝓢(V, ℂ)) (ρ : Fin 3 → 𝓢(V, ℝ)) : Packet →L[ℝ] Packet :=
  let P := affineAnnularVelocityRealCLM p
  let S := (schwartzCutoffL2CLM (F := C³) p).restrictScalars ℝ
  let N := physicalBesselSchwartzDrift 1 le_rfl ρ
  P.comp (P.comp N - N.comp S)

theorem rootProjectedNonaffineAnnularComm_apply
    (p : 𝓢(V, ℂ)) (ρ : Fin 3 → 𝓢(V, ℝ)) (z : Packet) :
    let P := affineAnnularVelocityRealCLM p
    let N := physicalBesselSchwartzDrift 1 le_rfl ρ
    rootProjectedNonaffineAnnularComm p ρ z =
      P (N (z - schwartzCutoffL2 p z) - (N z - P (N z))) := by
  intro P N
  change P (P (N z) - N (schwartzCutoffL2 p z)) =
    P (N (z - schwartzCutoffL2 p z) - (N z - P (N z)))
  rw [map_sub N]
  congr 1
  abel

private theorem continuous_physicalBesselSchwartzDrift_one :
    Continuous (fun ρ : Fin 3 → 𝓢(V, ℝ) => physicalBesselSchwartzDrift 1 le_rfl ρ) := by
  have hMul : Continuous (fun a : 𝓢(V, ℝ) => schwartzRealL2Multiplier a) :=
    continuous_schwartzRealL2Multiplier continuous_id
  change Continuous (fun ρ : Fin 3 → 𝓢(V, ℝ) => ∑ i : Fin 3,
    (schwartzRealL2Multiplier (ρ i)).comp
      (@physicalBesselDirectionalDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
        1 le_rfl (EuclideanSpace.basisFun (Fin 3) ℝ i)))
  exact continuous_finset_sum _ fun i _ =>
    (hMul.comp (continuous_apply i)).clm_comp continuous_const

/-- The physical cutoff drift is continuous in its Schwartz coefficients. -/
theorem continuous_physicalBesselSchwartzDrift_orderOne :
    Continuous (fun ρ : Fin 3 → 𝓢(V, ℝ) => physicalBesselSchwartzDrift 1 le_rfl ρ) :=
  continuous_physicalBesselSchwartzDrift_one

theorem continuous_rootProjectedNonaffineAnnularComm (p : 𝓢(V, ℂ)) :
    Continuous (fun ρ : Fin 3 → 𝓢(V, ℝ) => rootProjectedNonaffineAnnularComm p ρ) := by
  let P := affineAnnularVelocityRealCLM p
  let S := (schwartzCutoffL2CLM (F := C³) p).restrictScalars ℝ
  let N (ρ : Fin 3 → 𝓢(V, ℝ)) := physicalBesselSchwartzDrift 1 le_rfl ρ
  have hN : Continuous N := continuous_physicalBesselSchwartzDrift_one
  change Continuous (fun ρ => P.comp (P.comp (N ρ) - (N ρ).comp S))
  exact continuous_const.clm_comp ((continuous_const.clm_comp hN).sub (hN.clm_comp continuous_const))

set_option maxHeartbeats 800000 in
theorem norm_rootProjectedNonaffineAnnularComm_le
    (p : 𝓢(V, ℂ)) (ρ : Fin 3 → 𝓢(V, ℝ))
    {M : ℝ} (hM : 0 ≤ M) (hρ : ∀ i x, |ρ i x| ≤ M) :
    ‖rootProjectedNonaffineAnnularComm p ρ‖ ≤
      2 * (SchwartzMap.seminorm ℂ 0 0 p) ^ 2 * (9 * (2 * Real.pi) * M) := by
  let C := SchwartzMap.seminorm ℂ 0 0 p
  let D := 9 * (2 * Real.pi) * M
  let P := affineAnnularVelocityRealCLM p
  let S := (schwartzCutoffL2CLM (F := C³) p).restrictScalars ℝ
  let N := physicalBesselSchwartzDrift 1 le_rfl ρ
  have hC : 0 ≤ C := apply_nonneg _ _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by change 0 ≤ 2 * C ^ 2 * D; positivity)
  intro z
  change ‖P (P (N z) - N (S z))‖ ≤ (2 * C ^ 2 * D) * ‖z‖
  have hP (x : Packet) : ‖P x‖ ≤ C * ‖x‖ := norm_affineAnnularVelocity_le p x
  have hS (x : Packet) : ‖S x‖ ≤ C * ‖x‖ := norm_schwartzCutoffL2_le p x
  have hN (x : Packet) : ‖N x‖ ≤ D * ‖x‖ := norm_physicalBesselSchwartzDrift_le_of_bound ρ hM hρ x
  calc
    _ ≤ C * (‖P (N z)‖ + ‖N (S z)‖) := (hP _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC)
    _ ≤ C * (C * (D * ‖z‖) + D * (C * ‖z‖)) := mul_le_mul_of_nonneg_left
      (add_le_add ((hP _).trans (mul_le_mul_of_nonneg_left (hN z) hC))
        ((hN _).trans (mul_le_mul_of_nonneg_left (hS z) hD))) hC
    _ = _ := by ring

end NavierStokes
