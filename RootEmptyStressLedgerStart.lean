import AffineBandDiffusionCancellation
import AffineFrameAdjointDecay
import AffineBesselLeray

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

set_option maxHeartbeats 1500000 in
/-- The actual weak stress momentum of an empty initial velocity vanishes
    on the active strip. A zero initial boundary therefore gives a zero
    start row of the signed ledger. -/
theorem rootStressLedger_start_eq_zero_of_empty_velocity
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space) (ν : ℝ)
    {W : ℝ → Packet} {du z : Packet} (hW : ∀ r ∈ Icc a b, W r = 0)
    (hdu : HasDerivWithinAt W du (Icc a b) t) (hz : RepresentsFourierSobolev 2 (W t) z)
    (S : Stress) (start boundary : Packet) (hBoundary : boundary = 0) :
    let D := affineFrameInverseTranspose F
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    let linear := affineFramePacketStretch F F' (W t) + ν • affinePhysicalMetricDiffusion (affineEuclideanFrame F) z
    let neg := negativeBesselSnapshot (F := C³) 3 (by norm_num)
    ((velocityPressureStressL1 (W t) (M.compLpL 2 vol (W t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S : V → ComplexPressureStress)) →
    neg du - neg linear + affineBesselStressDivergence D 3 (by norm_num) S = start + boundary →
    start = 0 := by
  intro D M linear neg hS hInitial
  have hconst := (hasDerivWithinAt_const t (Icc a b) (0 : Packet)).congr hW (hW t ht)
  have hDZero : du = 0 := by
    have h := congrArg (fun A : ℝ →L[ℝ] Packet => A 1) ((uniqueDiffOn_Icc hab).eq ht hdu hconst)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h
  have hZZero : z = 0 := by
    rw [hW t ht] at hz
    change ∀ᵐ ξ ∂vol, z ξ = annularSobolevWeight 2 ξ • (𝓕 (0 : Packet) : Packet) ξ at hz
    rw [show (𝓕 (0 : Packet) : Packet) = 0 from (Lp.fourierTransformₗᵢ V C³).map_zero] at hz
    apply Lp.ext
    filter_upwards [hz, Lp.coeFn_zero (μ := vol) (p := 2) (E := C³)] with ξ hξ hZero
    change (0 : Packet) ξ = (0 : C³) at hZero
    rw [hξ, hZero]
    apply PiLp.ext
    intro i
    change annularSobolevWeight 2 ξ • (0 : ℂ) = 0
    exact smul_zero _
  have hLinearZero : linear = 0 := by
    dsimp only [linear]
    rw [hW t ht, hZZero, map_zero, map_zero, smul_zero, add_zero]
  have hStressZero : affineBesselStressDivergence D 3 (by norm_num) S = 0 := by
    have hL1Zero : velocityPressureStressL1 (0 : Packet) 0 = 0 := by
      have h := velocityPressureStressL1_add_left (0 : Packet) 0 0
      have hAdd : velocityPressureStressL1 (0 : Packet) 0 + velocityPressureStressL1 (0 : Packet) 0 =
          velocityPressureStressL1 (0 : Packet) 0 + 0 := by
        simpa only [zero_add, add_zero] using h.symm
      exact add_left_cancel hAdd
    rw [hW t ht, map_zero, hL1Zero] at hS
    have hSZero : S = 0 := by
      apply Lp.ext
      filter_upwards [hS, Lp.coeFn_zero (μ := vol) (p := 1) (E := ComplexPressureStress),
        Lp.coeFn_zero (μ := vol) (p := 2) (E := ComplexPressureStress)] with ξ hξ h₁ h₂
      change (0 : Lp ComplexPressureStress 1 vol) ξ = S ξ at hξ
      change (0 : Lp ComplexPressureStress 1 vol) ξ = (0 : ComplexPressureStress) at h₁
      change (0 : Stress) ξ = (0 : ComplexPressureStress) at h₂
      exact hξ.symm.trans (h₁.trans h₂.symm)
    rw [hSZero, affineBesselStressDivergence_eq_sum]
    simp only [map_zero, Finset.sum_const_zero]
  simpa only [hDZero, hLinearZero, sub_self, hStressZero, add_zero, hBoundary] using hInitial.symm

end NavierStokes
