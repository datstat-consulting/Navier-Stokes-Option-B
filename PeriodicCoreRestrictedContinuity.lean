import PeriodicCoreRestrictedSource
import AnnularRecurrentOwnership

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Classical

namespace NavierStokes

/-- The physical restricted source test is real-linear in its output
    detector, with the input mask fixed. -/
theorem periodicRestrictedConvectionSourceTest_sub (O : Finset WaveVector) (hO : 0 ∉ O)
    (S : Set PeriodicSourceIndex) (v w : WaveVector → ComplexVelocity) :
    periodicRestrictedConvectionSourceTest zero_lt_one O hO (v - w) S =
      periodicRestrictedConvectionSourceTest zero_lt_one O hO v S -
        periodicRestrictedConvectionSourceTest zero_lt_one O hO w S := by
  let G (x : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
    periodicRestrictedConvectionSourceTest zero_lt_one O hO x S
  let μ := (normalizedFrequencyMeasure (1 : ℝ)).prod (normalizedFrequencyMeasure 1)
  have hcoe (x : WaveVector → ComplexVelocity) : (G x : PeriodicSourceIndex → ℂ) =ᶠ[ae μ]
      (fun z => (starRingEnd ℂ) (restrictedConvectionSourceKernel O x S z) /
        ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) := by
    unfold G periodicRestrictedConvectionSourceTest periodicSourceTest
    have heq : (fun z : PeriodicSourceIndex => (1 : ℂ) ^ 4 *
        (starRingEnd ℂ) (restrictedConvectionSourceKernel O x S z) /
          ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) =
      (fun z => (starRingEnd ℂ) (restrictedConvectionSourceKernel O x S z) /
          ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) := by
      funext z
      simp
    rw [← heq]
    exact MemLp.coeFn_toLp _
  change G (v - w) = G v - G w
  apply Lp.ext
  filter_upwards [hcoe (v - w), hcoe v, hcoe w, Lp.coeFn_sub (G v) (G w)] with z h₁ h₂ h₃ h₄
  change G (v - w) z = (G v - G w) z
  rw [h₁, h₄]
  change _ = G v z - G w z
  rw [h₂, h₃]
  by_cases hs : z ∈ S
  · by_cases hz : z.1.1 + z.2.1 ∈ O
    · simp only [restrictedConvectionSourceKernel, Set.indicator_of_mem hs,
        fullConvectionSourceKernel, Set.indicator_of_mem
          (show z ∈ {z | z.1.1 + z.2.1 ∈ O} from hz)]
      change (starRingEnd ℂ) (frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
          (starRingEnd ℂ) ((v - w) (z.1.1 + z.2.1) z.2.2)) / _ =
        (starRingEnd ℂ) (frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
          (starRingEnd ℂ) (v (z.1.1 + z.2.1) z.2.2)) / _ -
        (starRingEnd ℂ) (frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
          (starRingEnd ℂ) (w (z.1.1 + z.2.1) z.2.2)) / _
      simp only [Pi.sub_apply, map_sub, map_mul, Complex.conj_conj, div_eq_mul_inv]
      ring
    · simp [restrictedConvectionSourceKernel, hs, fullConvectionSourceKernel, hz]
  · simp [restrictedConvectionSourceKernel, hs]

/-- Continuous output coefficients give a continuous physical source test,
    also for an infinite set of retained input pairs. -/
theorem continuousOn_periodicRestrictedConvectionSourceTest
    (O : Finset WaveVector) (hO : 0 ∉ O) (S : Set PeriodicSourceIndex)
    {I : Set ℝ} {v : ℝ → WaveVector → ComplexVelocity}
    (hv : ∀ k ∈ O, ContinuousOn (fun t => v t k) I) :
    ContinuousOn (fun t => periodicRestrictedConvectionSourceTest zero_lt_one O hO (v t) S) I := by
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim : Tendsto (fun s => 360 * ∑ k ∈ O, frequencyMagnitude k * ‖v s k - v t k‖ ^ 2)
      (𝓝[I] t) (𝓝 0) := by
    have h (k : WaveVector) (hk : k ∈ O) : Tendsto (fun s => frequencyMagnitude k * ‖v s k - v t k‖ ^ 2)
        (𝓝[I] t) (𝓝 0) := by
      have hc : Tendsto (fun s => v s k) (𝓝[I] t) (𝓝 (v t k)) := hv k hk t ht
      have hd : Tendsto (fun s => v s k - v t k) (𝓝[I] t) (𝓝 0) := by
        simpa only [sub_self] using hc.sub (tendsto_const_nhds (x := v t k))
      simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        (hd.norm.pow 2).const_mul (frequencyMagnitude k)
    simpa only [Finset.sum_const_zero, mul_zero] using (tendsto_finset_sum O h).const_mul 360
  filter_upwards [(tendsto_order.mp hlim).2 (ε ^ 2) (sq_pos_of_pos hε)] with s hs
  rw [dist_eq_norm, ← periodicRestrictedConvectionSourceTest_sub]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  have hbound := norm_sq_periodicRestrictedConvectionSourceTest_le zero_lt_one O hO (v s - v t) S
  simp only [one_pow, mul_one] at hbound
  exact hbound.trans_lt hs

end NavierStokes
