import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

private theorem fourThirds_toReal : (4 / 3 : ℝ≥0∞).toReal = (4 / 3 : ℝ) := by
  rw [ENNReal.toReal_div]
  norm_num

/-- The finite integral of the four-thirds power of the coordinate norm
    defines the usual Bochner time norm. -/
theorem exists_memLp_fourThirds_norm_eq_integral_rpow
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] {μ : Measure X}
    (z : X → H) (hm : AEStronglyMeasurable z μ)
    (hi : Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) μ) :
    ∃ hz : MemLp z (4 / 3) μ,
      ‖hz.toLp z‖ = (∫ t, ‖z t‖ ^ (4 / 3 : ℝ) ∂μ) ^ (3 / 4 : ℝ) := by
  have hn (t : X) : 0 ≤ ‖z t‖ ^ (4 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hlintegral : (∫⁻ t, ‖z t‖ₑ ^ (4 / 3 : ℝ) ∂μ) =
      ENNReal.ofReal (∫ t, ‖z t‖ ^ (4 / 3 : ℝ) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    apply lintegral_congr
    intro t
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  have hp₀ : (4 / 3 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (4 / 3 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by norm_num)
  have hz : MemLp z (4 / 3) μ := ⟨hm,
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hp_top).mpr
      (by rw [fourThirds_toReal, hlintegral]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hz, ?_⟩
  have hInv : (1 / (4 / 3 : ℝ)) = 3 / 4 := by norm_num
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top,
    fourThirds_toReal, hlintegral, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg hn),
    hInv]

end NavierStokes
