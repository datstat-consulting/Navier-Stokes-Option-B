import RootBandlimitedLpSixTime
import RootBandlimitedLpThreeTime
import RootMixedTimePressureBoundary

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem eLpNorm_product_le_of_slice_norm_le
    {X Y E H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedAddCommGroup H]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ 0) (hp' : p ≠ ∞)
    (g : X × Y → E) (hg : AEStronglyMeasurable g (μ.prod ν))
    (z : X → Lp H p ν) (h : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, ‖g (t, x)‖ₑ ≤ ‖z t x‖ₑ) :
    eLpNorm g p (μ.prod ν) ≤ eLpNorm z p μ := by
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hpInv : 0 ≤ p.toReal⁻¹ := inv_nonneg.mpr hp₀.le
  have hslice (t : X) :
      (∫⁻ x, ‖z t x‖ₑ ^ p.toReal ∂ν) = ‖z t‖ₑ ^ p.toReal := by
    rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',
      ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp₀.ne', ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',
    lintegral_prod _ (hg.enorm.pow_const _), one_div]
  apply ENNReal.rpow_le_rpow _ hpInv
  apply lintegral_mono_ae
  filter_upwards [h] with t ht
  rw [← hslice t]
  exact lintegral_mono_ae (ht.mono fun _ hx => ENNReal.rpow_le_rpow hx hp₀.le)

private theorem enorm_le_complexAffineVelocity (w : Space) : ‖w‖ₑ ≤ ‖complexAffineVelocity w‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := PiLp.norm_apply_le (complexAffineVelocity w) i
  change ‖(w i : ℂ)‖ ≤ ‖complexAffineVelocity w‖ at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

set_option maxHeartbeats 2000000 in
/-- The real physical root velocity inherits its spacetime cubic and
    quadratic budgets from the same compact-band time slices. The cubic
    estimate uses the radial dissipation, with no upper band-radius factor. -/
theorem memLp_and_eLpNorm_rootVelocity_on_product_of_radialGradient
    {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set V} (hK : IsCompact K)
    (u : ℝ → Packet) (w : Velocity)
    (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w ((volume : Measure Space).prod μ))
    (hBand : ∀ᵐ t ∂μ, u t ∈ packetFourierBand K)
    (hRep : ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, u t x = complexAffineVelocity (w (chart x, t)))
    {E B : ℝ} (hE : 0 ≤ E) (hEnergy : ∀ᵐ t ∂μ, ‖u t‖ ≤ E)
    (hInt : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) μ)
    (hGrad : (∫ t, (∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) ∂μ) ≤ B) :
    let ρ := (volume : Measure Space).prod μ
    let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * B)
    MemLp w 3 ρ ∧ eLpNorm w 3 ρ ≤ ENNReal.ofReal (Real.sqrt (E * U)) * (μ univ) ^ (1 / 12 : ℝ) ∧
      MemLp w 2 ρ ∧ eLpNorm w 2 ρ ≤ ENNReal.ofReal E * (μ univ) ^ (1 / 2 : ℝ) ∧
      MemLp u 4 μ ∧ eLpNorm u 4 μ ≤ ENNReal.ofReal E * (μ univ) ^ (1 / 4 : ℝ) := by
  intro ρ U
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hChart : MeasurePreserving (chart : V → Space) vol (volume : Measure Space) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let transform (z : ℝ × V) := (chart z.2, z.1)
  have hTransform : MeasurePreserving transform (μ.prod vol) ρ :=
    (hChart.prod (MeasurePreserving.id μ)).comp Measure.measurePreserving_swap
  let w₀ := w ∘ transform
  have hw₀ : AEStronglyMeasurable w₀ (μ.prod vol) := hw.comp_quasiMeasurePreserving hTransform.quasiMeasurePreserving
  have hNormEq (p : ℝ≥0∞) : eLpNorm w₀ p (μ.prod vol) = eLpNorm w p ρ :=
    eLpNorm_comp_measurePreserving hw hTransform
  obtain ⟨z₃, h₃meas, hRep₃⟩ := exists_aestronglyMeasurable_lpThree_of_ae_band hK u hu hBand
  obtain ⟨z₆, hRep₆, h₆, h₆cap⟩ := exists_memLp_two_lpSix_of_ae_band_radialGradient_budget
    hK u hu hBand hInt hGrad
  have h₃₆ : ∀ᵐ t ∂μ, (z₃ t : V → C³) =ᵐ[vol] (z₆ t : V → C³) := by
    filter_upwards [hRep₃, hRep₆] with t h₁ h₂
    exact h₁.trans h₂.symm
  obtain ⟨h₄, h₄cap⟩ := exists_memLp_four_of_same_slice_two_six u z₃ z₆ h₃meas h₆
    (hRep₃.mono fun _ ht => ht.symm) h₃₆ hE hEnergy
  have h₄le : eLpNorm z₃ 4 μ ≤ ENNReal.ofReal (Real.sqrt (E * U)) := by
    rw [← ENNReal.ofReal_toReal h₄.eLpNorm_ne_top, ← Lp.norm_toLp z₃ h₄]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le
      (h₄cap.trans (mul_le_mul_of_nonneg_left h₆cap hE)))
  have hTime₃ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (3 : ℝ≥0∞) ≤ 4) h₃meas
  have hExp : 1 / (3 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal = (1 / 12 : ℝ) := by norm_num
  rw [hExp] at hTime₃
  have hQ₂ : ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, ‖w₀ (t, x)‖ₑ ≤ ‖u t x‖ₑ := by
    filter_upwards [hRep] with t ht
    exact ht.mono fun x hx => by
      rw [hx]
      exact enorm_le_complexAffineVelocity (w (chart x, t))
  have hQ₃ : ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, ‖w₀ (t, x)‖ₑ ≤ ‖z₃ t x‖ₑ := by
    filter_upwards [hQ₂, hRep₃] with t ht h₃t
    filter_upwards [ht, h₃t] with x hx h₃x
    rwa [h₃x]
  have hw₃ := eLpNorm_product_le_of_slice_norm_le (by norm_num) (by norm_num) w₀ hw₀ z₃ hQ₃
  rw [hNormEq] at hw₃
  have hCub := hw₃.trans (hTime₃.trans (mul_le_mul_left h₄le _))
  have hw₂ := eLpNorm_product_le_of_slice_norm_le (by norm_num) (by norm_num) w₀ hw₀ u hQ₂
  rw [hNormEq] at hw₂
  have hTime₂ : eLpNorm u 2 μ ≤ ENNReal.ofReal E * (μ univ) ^ (1 / 2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat, one_div, mul_comm] using
      (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hEnergy)
  have hTime₄ : eLpNorm u 4 μ ≤ ENNReal.ofReal E * (μ univ) ^ (1 / 4 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat, one_div, mul_comm] using
      (eLpNorm_le_of_ae_bound (p := (4 : ℝ≥0∞)) hEnergy)
  have hFin {A r : ℝ} (hr : 0 ≤ r) : ENNReal.ofReal A * (μ univ) ^ r < ∞ :=
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top μ univ))).lt_top
  exact ⟨⟨hw, hCub.trans_lt (hFin (by norm_num))⟩, hCub,
    ⟨hw, hw₂.trans_lt (hTime₂.trans_lt (hFin (by norm_num)))⟩, hw₂.trans hTime₂,
    ⟨hu, hTime₄.trans_lt (hFin (by norm_num))⟩, hTime₄⟩

#print axioms memLp_and_eLpNorm_rootVelocity_on_product_of_radialGradient

end NavierStokes
