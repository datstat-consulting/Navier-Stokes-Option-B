import PeriodicFullSourceOutputSupport

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

private theorem finiteSourceTest_one_filter_nonzero_inputs
    (J : Finset PeriodicSourceIndex) (H : PeriodicSourceIndex → ℂ) :
    finitePeriodicSourceTest 1 J H =
      finitePeriodicSourceTest 1 (J.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) H := by
  classical
  rw [finitePeriodicSourceTest_one_eq_sum, finitePeriodicSourceTest_one_eq_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hm : z.1.1 = 0 <;> by_cases hn : z.2.1 = 0
  all_goals
    change ((starRingEnd ℂ) (H z) /
      ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) • physicalPeriodicSourceBasis z =
      if z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 then
        ((starRingEnd ℂ) (H z) /
          ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) • physicalPeriodicSourceBasis z else 0
    simp [hm, hn, frequencyMagnitude, waveLengthSq]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- The complete source test pairs with an absolutely summable
    two-frequency Fourier series without a finite input truncation. -/
theorem SolvesOn.inner_periodicSourceTest_eq_tsum
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H))
    (hsum : Summable (fun z : PeriodicSourceIndex =>
      velocityFourierCoeff (fun x => u (x, t)) z.1.1 z.1.2 *
        velocityFourierCoeff (fun x => u (x, t)) z.2.1 z.2.2 * H z)) :
    ⟪periodicSourceTest zero_lt_one H hH, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      ∑' z : PeriodicSourceIndex,
        velocityFourierCoeff (fun x => u (x, t)) z.1.1 z.1.2 *
          velocityFourierCoeff (fun x => u (x, t)) z.2.1 z.2.2 * H z := by
  classical
  let c := velocityFourierCoeff (fun x => u (x, t))
  let f (z : PeriodicSourceIndex) := c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z
  let P := normalizedFourierSourceAt hu zero_lt_one 0 t
  have hfinite (J : Finset PeriodicSourceIndex) :
      ⟪finitePeriodicSourceTest 1 J H, P⟫_ℂ = ∑ z ∈ J, f z := by
    let J' := J.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0
    have hJ (z : PeriodicSourceIndex) (hz : z ∈ J') : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 :=
      (Finset.mem_filter.mp hz).2
    have ht' : physicalTime (1 : ℝ) 0 t ∈ Ico 0 T := by simpa [physicalTime] using ht
    have hsource := hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' J' hJ H
    have hclock : physicalTime (1 : ℝ) 0 t = t := by simp [physicalTime]
    simp only [hclock] at hsource
    rw [finiteSourceTest_one_filter_nonzero_inputs, hsource]
    change (∑ z ∈ J', f z) = ∑ z ∈ J, f z
    rw [show J' = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hm : z.1.1 = 0 <;> by_cases hn : z.2.1 = 0 <;>
      simp [f, c, hm, hn, hmean]
  have hlim : Tendsto (fun J : Finset PeriodicSourceIndex => ⟪finitePeriodicSourceTest 1 J H, P⟫_ℂ)
      atTop (𝓝 ⟪periodicSourceTest zero_lt_one H hH, P⟫_ℂ) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp (tendsto_finitePeriodicSourceTest zero_lt_one H hH)
  have hseries : Tendsto (fun J : Finset PeriodicSourceIndex => ∑ z ∈ J, f z) atTop (𝓝 (∑' z, f z)) := hsum.hasSum
  simp_rw [hfinite] at hlim
  exact tendsto_nhds_unique hlim hseries

end NavierStokes
