import PeriodicAffineReceiverSupport

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 2500000 in
/-- The actual localized Taylor receiver remains a compact moving test
    with a jointly continuous derivative in the affine chart. -/
theorem PeriodicRetainedTransitionTest.affinePullbackTaylorReceiver_regular
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L r s radius l h origin M : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (chart : FloorTaylorChart r s radius)
    (hχsmooth : ∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x)))
    (hDχ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
      (Icc r s ×ˢ (univ : Set Space)))
    (c : ℝ → WaveVector → ComplexVelocity) (hc : ∀ n, ContinuousOn (fun t => c t n) (Icc r s))
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hcenter : ContinuousOn center (Icc l h))
    (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc l h))
    (hclock : MapsTo (physicalTime scale origin) (Icc l h) (Icc r s)) :
    let Ψ := affinePullbackMovingTest scale origin center e (test.movingTaylorReceiverAt chart M c)
    ∃ C : Set Space, IsCompact C ∧
      (∀ t ∈ Icc l h, ContDiff ℝ 1 (Ψ t)) ∧
      (∀ t ∈ Icc l h, tsupport (Ψ t) ⊆ C) ∧
      ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (Icc l h ×ˢ (univ : Set Space)) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (Icc l h ×ˢ (univ : Set Space)) := by
  intro Ψ
  obtain ⟨C, hC, hsmooth, hsupp, hΨ, hDΨ⟩ := test.movingTaylorReceiverAt_regular chart hχsmooth hDχ M c hc
  obtain ⟨hsmooth', hΨ', hDΨ'⟩ := affinePullbackMovingTest_regular scale center e hcenter he hclock
    (test.movingTaylorReceiverAt chart M c) hsmooth hΨ hDΨ
  obtain ⟨C', hC', hsupp'⟩ := affinePullbackMovingTest_uniform_support scale center e hcenter he hclock
    (test.movingTaylorReceiverAt chart M c) C hC hsupp
  exact ⟨C', hC', hsmooth', hsupp', hΨ', hDΨ'⟩

end NavierStokes
