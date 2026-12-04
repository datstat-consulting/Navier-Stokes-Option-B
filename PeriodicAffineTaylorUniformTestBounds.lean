import PeriodicAffineTaylorUniformC1
import PeriodicAffineTaylorUniformSupport
import PeriodicAffineTaylorReceiverRegular

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3500000 in
/-- One support, affine-core bound, and test integral bound work for all
    retained Taylor receivers, regardless of their masks or selectors. -/
theorem SolvesOn.exists_uniform_affineTaylorReceiver_testBounds
    {T ν r s radius l h origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T)
    (M : ℝ) (N : ℕ) (chart : FloorTaylorChart r s radius)
    (hχsmooth : ∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x)))
    (hDχ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
      (Icc r s ×ˢ (univ : Set Space)))
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center (Icc l h))
    (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc l h))
    (hclock : MapsTo (physicalTime scale origin) (Icc l h) (Icc r s))
    (E₀ : ℝ) (hE₀ : 0 ≤ E₀) (hframe : ∀ t ∈ Icc l h, ‖(e t).toContinuousLinearMap‖ ≤ E₀) :
    ∃ C : Set Space, IsCompact C ∧ ∃ R > (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ (K : Finset ℤ) (E : Finset WaveVector) (A : ℝ) (test : PeriodicRetainedTransitionTest K N E A),
      let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
      let Ψ := affinePullbackMovingTest scale origin center e (test.movingTaylorReceiverAt chart M c)
      (∀ t ∈ Icc l h, ContDiff ℝ 1 (Ψ t)) ∧
      (∀ t ∈ Icc l h, tsupport (Ψ t) ⊆ C) ∧
      ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (Icc l h ×ˢ (univ : Set Space)) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (Icc l h ×ˢ (univ : Set Space)) ∧
      (∀ t ∈ Icc l h, ∀ y ∈ tsupport (Ψ t), ‖e t y‖ ≤ R) ∧
      (∀ t ∈ Icc l h, (∫ y, (‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖)) ≤ L) := by
  classical
  obtain ⟨C, hC, hsupport⟩ := chart.exists_uniform_affineTaylorReceiver_support scale center e hc he hclock
  obtain ⟨D, hD, hC1⟩ := hu.exists_uniform_affineTaylorReceiver_C1 hν hr hs M N chart hχsmooth hDχ
    scale center e hclock E₀ hE₀ hframe
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := 1 + E₀ * max 0 B
  let L := 1 + ∫ _y in C, (2 * D)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 ≤ L := by
    dsimp only [L]
    have h : 0 ≤ (∫ _y in C, (2 * D)) := integral_nonneg fun _ => by positivity
    linarith
  refine ⟨C, hC, R, hR, L, hL, ?_⟩
  intro K E A test c Ψ
  have hc' (n : WaveVector) : ContinuousOn (fun q => c q n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  obtain ⟨_, _, hsmooth, _, hΨ, hDΨ⟩ := test.affinePullbackTaylorReceiver_regular chart hχsmooth hDχ c hc'
    scale center e hc he hclock
  refine ⟨hsmooth, hsupport K N E A M test c, hΨ, hDΨ, ?_, ?_⟩
  · intro t ht y hy
    have hyC : y ∈ C := hsupport K N E A M test c t ht hy
    have hyB : ‖y‖ ≤ max 0 B := (hB y hyC).trans (le_max_right _ _)
    calc
      _ ≤ ‖(e t).toContinuousLinearMap‖ * ‖y‖ := (e t).toContinuousLinearMap.le_opNorm y
      _ ≤ E₀ * max 0 B := mul_le_mul (hframe t ht) hyB (norm_nonneg _) hE₀
      _ ≤ R := by dsimp only [R]; linarith
  · intro t ht
    let f (y : Space) := ‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖
    have hf : Continuous f := (hsmooth t ht).continuous.norm.add ((hsmooth t ht).continuous_fderiv one_ne_zero).norm
    have hzero (y : Space) (hy : y ∉ C) : f y = 0 := by
      have hy' : y ∉ tsupport (Ψ t) := fun h => hy (hsupport K N E A M test c t ht h)
      simp only [f, image_eq_zero_of_notMem_tsupport hy', fderiv_of_notMem_tsupport ℝ hy', norm_zero, add_zero]
    have hpoint (y : Space) : f y ≤ 2 * D := by
      have h := hC1 t ht K E A test y
      dsimp only [f]
      linarith [h.1, h.2]
    calc
      _ = ∫ y in C, f y := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ ≤ ∫ _y in C, (2 * D) := setIntegral_mono_on (hf.continuousOn.integrableOn_compact hC)
        (continuous_const.continuousOn.integrableOn_compact hC) hC.measurableSet (fun y _ => hpoint y)
      _ ≤ L := by dsimp only [L]; linarith

end NavierStokes
