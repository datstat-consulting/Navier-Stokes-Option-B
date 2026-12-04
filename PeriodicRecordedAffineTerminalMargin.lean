import PeriodicAffineClusterVelocityNormCap

open Set

namespace NavierStokes

/-- A cluster at the chart-scaled level has a fixed normalized terminal
    margin when its heat cutoff is at most proportional to that scale. -/
theorem le_normalized_terminal_margin_of_scaledFrontier
    {scale cutoff ratio frontier level : ℝ}
    (hscale : 0 < scale) (hcutoff : 0 < cutoff) (hratio : 0 < ratio)
    (hfrontier : 0 ≤ frontier) (hlevel : scale * frontier ≤ level) (hsize : cutoff ≤ ratio * scale) :
    Real.sqrt frontier / (4 * ratio) ≤ Real.sqrt scale * (Real.sqrt level / (4 * cutoff)) := by
  have hC : 0 < 4 * cutoff := by positivity
  have hR : 0 < 4 * ratio * scale := by positivity
  have hS : Real.sqrt scale * Real.sqrt (scale * frontier) = scale * Real.sqrt frontier := by
    rw [Real.sqrt_mul hscale.le, ← mul_assoc, ← pow_two, Real.sq_sqrt hscale.le]
  calc
    _ = (scale * Real.sqrt frontier) / (4 * ratio * scale) := by field_simp [hscale.ne', hratio.ne']
    _ ≤ (scale * Real.sqrt frontier) / (4 * cutoff) :=
      div_le_div_of_nonneg_left (by positivity) hC (by linarith only [hsize])
    _ = Real.sqrt scale * (Real.sqrt (scale * frontier) / (4 * cutoff)) := by rw [← mul_div_assoc, hS]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hlevel) hC.le) (Real.sqrt_nonneg _)

/-- The proportional input cutoffs in a sampled collar give a fixed
    amplitude allowance for the terminal comparison. -/
theorem le_normalized_terminal_margin_of_collar_parent
    {scale A frontier level : ℝ}
    (hscale : 0 < scale) (hA : 0 < A) (hfrontier : 0 ≤ frontier)
    (hlevel : scale * frontier ≤ level) :
    Real.sqrt frontier / (16 * A) ≤ Real.sqrt scale * (Real.sqrt level / (4 * (4 * (A * scale)))) := by
  have h := le_normalized_terminal_margin_of_scaledFrontier (cutoff := 4 * (A * scale)) (ratio := 4 * A)
    hscale (by positivity) (by positivity) hfrontier hlevel (by ring_nf; rfl)
  simpa only [show (4 : ℝ) * (4 * A) = 16 * A by ring] using h

#print axioms le_normalized_terminal_margin_of_scaledFrontier
#print axioms le_normalized_terminal_margin_of_collar_parent

end NavierStokes
