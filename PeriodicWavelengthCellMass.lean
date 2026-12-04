import SpatialEnergy
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set

namespace NavierStokes

/-- A critical point amplitude persists across one wavelength cell
    under a bound on the derivative in that cell. -/
theorem half_amplitude_le_norm_on_wavelengthCell
    {f : Space → Space} (hf : Differentiable ℝ f) (x : Space)
    {scale c D : ℝ} (hscale : 0 < scale) (hc : 0 < c) (hD : 0 < D)
    (hpoint : c * scale ≤ ‖f x‖)
    (hderiv : ∀ y ∈ Metric.closedBall x (c / (2 * D * scale)), ‖fderiv ℝ f y‖ ≤ D * scale ^ 2)
    {y : Space} (hy : y ∈ Metric.closedBall x (c / (2 * D * scale))) :
    c * scale / 2 ≤ ‖f y‖ := by
  let r := c / (2 * D * scale)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall x r)
    (fun z _ => hf z) hderiv (convex_closedBall x r) (Metric.mem_closedBall_self hr) hy
  have hdist : ‖y - x‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
  have hdiff : ‖f x - f y‖ ≤ c * scale / 2 := by
    rw [norm_sub_rev]
    calc
      _ ≤ D * scale ^ 2 * ‖y - x‖ := hd
      _ ≤ D * scale ^ 2 * r := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = _ := by dsimp only [r]; field_simp [hD.ne', hscale.ne']
  have hsum : ‖f x‖ ≤ ‖f x - f y‖ + ‖f y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f x - f y) (f y)
  linarith only [hpoint, hdiff, hsum]

private theorem norm_sq_le_squaredSpeed (v : Space) : ‖v‖ ^ 2 ≤ squaredSpeed v := by
  have h : ‖v‖ ≤ Real.sqrt (squaredSpeed v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (squaredSpeed v))).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (squaredSpeed_nonneg v)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (squaredSpeed_nonneg v))

private theorem volume_real_wavelengthCell (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Space).real (Metric.closedBall x r) = (2 * r) ^ 3 := by
  rw [Measure.real, volume_pi_closedBall x hr]
  simp [Real.volume_closedBall, hr, ENNReal.toReal_pow]

/-- The point amplitude and local derivative frontier imply reciprocal
    wavelength kinetic mass in the same physical coordinate cube. -/
theorem reciprocal_scale_le_integral_squaredSpeed_wavelengthCell
    {f : Space → Space} (hf : Differentiable ℝ f) (x : Space)
    {scale c D : ℝ} (hscale : 0 < scale) (hc : 0 < c) (hD : 0 < D)
    (hpoint : c * scale ≤ ‖f x‖)
    (hderiv : ∀ y ∈ Metric.closedBall x (c / (2 * D * scale)), ‖fderiv ℝ f y‖ ≤ D * scale ^ 2) :
    c ^ 5 / (4 * D ^ 3 * scale) ≤ ∫ y in Metric.closedBall x (c / (2 * D * scale)), squaredSpeed (f y) := by
  let r := c / (2 * D * scale)
  let B := Metric.closedBall x r
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hK : IsCompact B := isCompact_closedBall _ _
  have hfb : IntegrableOn (fun y => squaredSpeed (f y)) B :=
    (smooth_squaredSpeed.continuous.comp hf.continuous).continuousOn.integrableOn_compact hK
  letI : IsFiniteMeasure ((volume : Measure Space).restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hLower (y : Space) (hy : y ∈ B) : (c * scale / 2) ^ 2 ≤ squaredSpeed (f y) :=
    (pow_le_pow_left₀ (by positivity) (half_amplitude_le_norm_on_wavelengthCell hf x hscale hc hD
      hpoint hderiv hy) 2).trans (norm_sq_le_squaredSpeed _)
  calc
    _ = (volume : Measure Space).real B * (c * scale / 2) ^ 2 := by
      rw [volume_real_wavelengthCell x hr]
      dsimp only [r]
      field_simp [hD.ne', hscale.ne']
      ring
    _ = ∫ _y in B, (c * scale / 2) ^ 2 := (setIntegral_const _).symm
    _ ≤ _ := setIntegral_mono_on (integrable_const _) hfb hK.measurableSet hLower

#print axioms half_amplitude_le_norm_on_wavelengthCell
#print axioms reciprocal_scale_le_integral_squaredSpeed_wavelengthCell

end NavierStokes
