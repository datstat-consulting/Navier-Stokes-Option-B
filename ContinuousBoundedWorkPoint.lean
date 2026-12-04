import IntervalWorkSplit
import HilbertChargedNormingPacket

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- Charged continuous work dominated by a state norm forces that norm
    to be large at a time in the same window. -/
theorem continuous_boundedWork_forces_state_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b δ Z : ℝ} (hab : a < b) (hZ : 0 < Z)
    (u : ℝ → H) (work : ℝ → ℝ) (hu : ContinuousOn u (Icc a b))
    (hwork : ContinuousOn work (Icc a b))
    (hpointwise : ∀ t ∈ Icc a b, |work t| ≤ Z * ‖u t‖)
    (hcharge : δ ≤ |∫ t in a..b, work t|) :
    ∃ t ∈ Icc a b, δ / (Z * (b - a)) ≤ ‖u t‖ := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hu.norm
  have hmax' : ∀ t ∈ Icc a b, ‖u t‖ ≤ ‖u t₀‖ := isMaxOn_iff.mp hmax
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : |work t| ≤ Z * ‖u t₀‖ :=
    (hpointwise t ht).trans (mul_le_mul_of_nonneg_left (hmax' t ht) hZ.le)
  have hint : |∫ t in a..b, work t| ≤ (b - a) * (Z * ‖u t₀‖) := by
    calc
      _ ≤ ∫ t in a..b, |work t| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := work) hab.le
      _ ≤ ∫ _ in a..b, Z * ‖u t₀‖ :=
        intervalIntegral.integral_mono_on hab.le (hwork.abs.intervalIntegrable_of_Icc hab.le)
          intervalIntegrable_const hpoint
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨t₀, ht₀, ?_⟩
  have hden : 0 < Z * (b - a) := mul_pos hZ (sub_pos.mpr hab)
  apply (div_le_iff₀ hden).2
  nlinarith only [hcharge, hint]

end NavierStokes
