import PeriodicAffineFiniteSourceUniformBound
import PeriodicAffinePacketTimeBound

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- A source bound can be fixed before the moving affine test, once the
    scale and the finite mode set have been chosen. -/
theorem exists_uniform_affineMovingResidualPhysicalTest_sourceBound
    {duration origin M E R L ceiling : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (horigin : 0 ≤ origin) (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    ∃ B > (0 : ℝ), ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
      (Ψ : ℝ → Space → Space),
      (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
        ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      (∃ K : Set Space, IsCompact K ∧ ∀ t ∈ Icc 0 duration,
        ContDiff ℝ 1 (Ψ t) ∧ tsupport (Ψ t) ⊆ K) →
      (∀ t ∈ Icc 0 duration, ∀ y ∈ tsupport (Ψ t), ‖e t y‖ ≤ R) →
      (∀ t ∈ Icc 0 duration, (∫ y, (‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖)) ≤ L) →
      (∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ ceiling) →
      ∀ t ∈ Icc 0 duration,
        ∀ hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
          affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
          2 (ownershipTimeMeasure origin (physicalTime scale origin t)),
        ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
          affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ≤ B := by
  let N := ∑ n ∈ annularCutoffModes M, ‖modePhase n‖
  let W := ∑ z ∈ affineResidualInputPairs M S,
    (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹
  let C := (E ^ 3 * N + E ^ 2 * (2 + N * R)) * L * Real.sqrt W
  let A := (scale : ℝ) ^ 2 * C
  let B := 1 + A * Real.sqrt (max 0 ceiling)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hphase (n : WaveVector) (hn : n ∈ annularCutoffModes M) : ‖modePhase n‖ ≤ N :=
    Finset.single_le_sum (fun m _ => norm_nonneg (modePhase m)) hn
  refine ⟨B, hB, ?_⟩
  intro center e Ψ hframe hsupport hcore htest hclock t ht hg
  obtain ⟨K, hK, hsmooth⟩ := hsupport
  have hstart : origin ≤ physicalTime scale origin t := by
    have h := physicalTime_monotone (scale : ℝ) origin ht.1
    simpa only [physicalTime, mul_zero, zero_add] using h
  have hnormalized : normalizedTime scale origin (physicalTime scale origin t) = t := by
    have hs : (scale : ℝ) ≠ 0 := scale.ne_zero
    unfold normalizedTime physicalTime
    field_simp [hs]
    <;> ring
  have hpoint (q : ℝ) (hq : q ∈ Ioc origin (physicalTime scale origin t)) :
      ‖(((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ≤ A := by
    let τ := normalizedTime scale origin q
    have hτ : τ ∈ Icc 0 duration := by
      constructor
      · dsimp only [τ, normalizedTime]
        exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq.1.le)
      · exact ((normalizedTime_monotone (scale : ℝ) origin hq.2).trans_eq hnormalized).trans ht.2
    have hΨc : HasCompactSupport (Ψ τ) := hK.of_isClosed_subset (isClosed_tsupport _) (hsmooth τ hτ).2
    have hsource : ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ≤ C := by
      dsimp only [affineMovingResidualPhysicalTest]
      exact norm_finiteAffineResidualSourceTest_le_uniform ha hE hR hN hL S hS hphase (e τ)
        (hframe τ hτ).1 (hframe τ hτ).2 (center τ) (hsmooth τ hτ).1 hΨc
        (hcore τ hτ) (htest τ hτ)
    dsimp only [A]
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ha)]
    exact mul_le_mul_of_nonneg_left hsource (sq_nonneg _)
  exact (norm_ownershipTime_toLp_le_of_pointwise horigin hstart (hclock t ht) hA hg hpoint).trans
    (le_add_of_nonneg_left zero_le_one)

end NavierStokes
