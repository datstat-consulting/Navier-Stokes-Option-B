import RootStressBesselSplit
import RootForceFourierRestriction

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- The low modes of the actual projected stress force have a small
    negative Bessel coordinate using only the integral of the stress. -/
theorem norm_cutoffL2_affineBesselStressDivergence_low
    {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r)
    (G : C³ ≃L[ℂ] C³) (S : Lp ComplexPressureStress 1 vol) (T : Lp ComplexPressureStress 2 vol)
    (hST : (S : V → ComplexPressureStress) =ᵐ[vol] (T : V → ComplexPressureStress)) :
    let hB : MeasurableSet (Metric.ball (0 : V) r) := Metric.isOpen_ball.measurableSet
    ‖cutoffL2 hB (affineBesselStressDivergence G s hs T)‖ ≤
      (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
        (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) * r ^ (5 / 2 : ℝ) * ‖S‖ := by
  intro hB
  let B := Metric.ball (0 : V) r
  let z := affineBesselStressDivergence G s hs T
  obtain ⟨lo, hlo, hb⟩ := exists_root_lowBesselStressDivergence_of_integrable (zero_le_one.trans hs) hr G S
  have heq : lo = cutoffL2 hB z := by
    apply Lp.ext
    rw [affineBesselStressDivergenceL1_eq_of_ae G S T hST] at hlo
    filter_upwards [hlo, ae_cutoffL2_eq hB z,
      ae_affineBesselStressDivergence_reweight G hs (by norm_num : (1 : ℝ) ≤ 3) T]
      with ξ h₁ h₂ h₃
    change lo ξ = B.indicator _ ξ at h₁
    change cutoffL2 hB z ξ = B.indicator z ξ at h₂
    change z ξ = _ at h₃
    by_cases hξ : ξ ∈ B
    · rw [h₁, h₂, indicator_of_mem hξ, indicator_of_mem hξ, h₃]
    · rw [h₁, h₂, indicator_of_notMem hξ, indicator_of_notMem hξ]
  rw [← heq]
  exact hb

/-- The physical low force inherits the low stress estimate whenever its
    negative Bessel coordinate is the projected stress divergence. -/
theorem norm_negativeBesselSnapshot_low_of_projected_stress
    {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r)
    (G : C³ ≃L[ℂ] C³) (S : Lp ComplexPressureStress 1 vol) (T : Lp ComplexPressureStress 2 vol)
    (hST : (S : V → ComplexPressureStress) =ᵐ[vol] (T : V → ComplexPressureStress))
    (u : Packet)
    (hu : negativeBesselSnapshot s (zero_le_one.trans hs) u = affineBesselStressDivergence G s hs T) :
    let hB : MeasurableSet (Metric.ball (0 : V) r) := Metric.isOpen_ball.measurableSet
    ‖negativeBesselSnapshot s (zero_le_one.trans hs) (𝓕⁻ (cutoffL2 hB (𝓕 u : Packet)) : Packet)‖ ≤
      (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
        (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) * r ^ (5 / 2 : ℝ) * ‖S‖ := by
  intro hB
  rw [negativeBesselSnapshot_fourier_restriction, hu]
  exact norm_cutoffL2_affineBesselStressDivergence_low hs hr G S T hST

end NavierStokes
