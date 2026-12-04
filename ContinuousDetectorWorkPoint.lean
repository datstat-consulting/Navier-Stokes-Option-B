import IntervalWorkSplit
import HilbertChargedNormingPacket

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- Charged continuous detector work forces a quantitative state norm
    at a time in the same window, using a uniform detector norm bound. -/
theorem continuous_detectorWork_forces_state_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b δ Z : ℝ} (hab : a < b) (hZ : 0 < Z)
    (u g : ℝ → H) (hu : ContinuousOn u (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ Z)
    (hcharge : δ ≤ |∫ t in a..b, ⟪u t, g t⟫_ℝ|) :
    ∃ t ∈ Icc a b, δ / (Z * (b - a)) ≤ ‖u t‖ := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hu.norm
  have hmax' : ∀ t ∈ Icc a b, ‖u t‖ ≤ ‖u t₀‖ := isMaxOn_iff.mp hmax
  have hpair : ContinuousOn (fun t => ⟪u t, g t⟫_ℝ) (Icc a b) := hu.inner hg
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : |⟪u t, g t⟫_ℝ| ≤ ‖u t₀‖ * Z :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hmax' t ht) (hgnorm t ht) (norm_nonneg _) (norm_nonneg _))
  have hint : |∫ t in a..b, ⟪u t, g t⟫_ℝ| ≤ (b - a) * (‖u t₀‖ * Z) := by
    calc
      _ ≤ ∫ t in a..b, |⟪u t, g t⟫_ℝ| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun t => ⟪u t, g t⟫_ℝ) hab.le
      _ ≤ ∫ _ in a..b, ‖u t₀‖ * Z :=
        intervalIntegral.integral_mono_on hab.le (hpair.abs.intervalIntegrable_of_Icc hab.le)
          intervalIntegrable_const hpoint
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨t₀, ht₀, ?_⟩
  have hden : 0 < Z * (b - a) := mul_pos hZ (sub_pos.mpr hab)
  apply (div_le_iff₀ hden).2
  nlinarith only [hcharge, hint]

end NavierStokes
