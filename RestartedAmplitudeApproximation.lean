import FiniteRestartAmplitudeNet

open Set

namespace NavierStokes

/-- Uniform approximation of two primitives controls every restarted
    amplitude, with twice the pointwise approximation error. -/
theorem restarted_amplitude_error_le {f g : ℝ → ℝ} {r t δ : ℝ}
    (hr : |f r - g r| ≤ δ) (ht : |f t - g t| ≤ δ) :
    abs (|f t - f r| - |g t - g r|) ≤ 2 * δ := by
  calc
    _ ≤ |(f t - f r) - (g t - g r)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(f t - g t) - (f r - g r)| := by congr 1 <;> ring
    _ ≤ |f t - g t| + |f r - g r| := abs_sub _ _
    _ ≤ δ + δ := add_le_add ht hr
    _ = 2 * δ := by ring

end NavierStokes
