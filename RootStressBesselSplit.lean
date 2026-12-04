import RootBesselStressWeight
import RootHighBesselCoordinate
import RootLowStressBessel

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L¹" F:max => Lp F 1 vol
local notation "L²" F:max => Lp F 2 vol

/-- For one stress in both integrability classes, sum its exact Fourier
    pieces in order `-s`. The low ball uses its integrable stress and
    the exterior uses its order-minus-one divergence. -/
theorem norm_root_affineBesselStressDivergence_le_of_frequency_split
    {s R : ℝ} (hs : 1 ≤ s) (hR : 0 ≤ R)
    (G : C³ ≃L[ℂ] C³)
    (S : L¹ ComplexPressureStress) (T : L² ComplexPressureStress)
    (hST : (S : V → ComplexPressureStress) =ᵐ[vol] (T : V → ComplexPressureStress)) :
    ‖affineBesselStressDivergence G s hs T‖ ≤
      (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
        (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) * R ^ (5 / 2 : ℝ) * ‖S‖ +
      (1 + R ^ 2) ^ (-(s - 1) / 2) * ‖affineBesselStressDivergence G 1 le_rfl T‖ := by
  let B := Metric.ball (0 : V) R
  let z := affineBesselStressDivergence G s hs T
  let z₁ := affineBesselStressDivergence G 1 le_rfl T
  obtain ⟨lo, hlo, hLoNorm⟩ :=
    exists_root_lowBesselStressDivergence_of_integrable (zero_le_one.trans hs) hR G S
  obtain ⟨A, hA, hExterior⟩ := exists_root_highBesselCoordinateOperator (F := C³)
    (sub_nonneg.mpr hs) hR
  have hLow : (lo : V → C³) =ᵐ[vol] B.indicator (z : V → C³) := by
    rw [affineBesselStressDivergenceL1_eq_of_ae G S T hST] at hlo
    filter_upwards [hlo, ae_affineBesselStressDivergence_reweight G hs (by norm_num : (1 : ℝ) ≤ 3) T]
      with ξ h₁ h₂
    change lo ξ = B.indicator _ ξ at h₁
    change z ξ = _ at h₂
    by_cases h : ξ ∈ B
    · rw [indicator_of_mem h] at h₁ ⊢
      exact h₁.trans h₂.symm
    · rw [indicator_of_notMem h] at h₁ ⊢
      exact h₁
  have hHigh : (A z₁ : V → C³) =ᵐ[vol] Bᶜ.indicator (z : V → C³) := by
    filter_upwards [hExterior z₁, ae_affineBesselStressDivergence_reweight G hs le_rfl T]
      with ξ h₁ h₂
    change A z₁ ξ = Bᶜ.indicator _ ξ at h₁
    change z ξ = _ at h₂
    by_cases h : ξ ∈ Bᶜ
    · rw [indicator_of_mem h, h₂, show 1 - s = -(s - 1) by ring]
      rw [indicator_of_mem h] at h₁
      change A z₁ ξ = annularSobolevWeight (-(s - 1)) ξ • z₁ ξ at h₁
      refine h₁.trans ?_
      apply PiLp.ext
      intro i
      change annularSobolevWeight (-(s - 1)) ξ • (z₁ ξ) i =
        (annularSobolevWeight (-(s - 1)) ξ : ℂ) * (z₁ ξ) i
      exact Complex.real_smul
    · rw [indicator_of_notMem h]
      rwa [indicator_of_notMem h] at h₁
  have hsum : z = lo + A z₁ := by
    apply Lp.ext
    filter_upwards [hLow, hHigh, Lp.coeFn_add lo (A z₁)] with ξ h₁ h₂ h₃
    rw [h₃, Pi.add_apply, h₁, h₂]
    by_cases h : ξ ∈ B
    · rw [indicator_of_mem h, indicator_of_notMem (not_not_intro h), add_zero]
    · rw [indicator_of_notMem h, indicator_of_mem (show ξ ∈ Bᶜ from h), zero_add]
  change ‖z‖ ≤ _
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add hLoNorm (A.le_of_opNorm_le hA z₁))

end NavierStokes
