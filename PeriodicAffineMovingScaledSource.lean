import PeriodicAffineFiniteSourceScaledBound
import PeriodicAffinePacketTimeBound

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The moving source test is bounded using its actual parabolic time
    window and the inverse-scale receiver estimate. The finite frequency
    weight remains explicit. -/
theorem norm_affineMovingResidualPhysicalTest_le_scaled
    {duration origin M E R N L : ℝ} (scale : ℝˣ) (ha : 0 < (scale : ℝ))
    (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (hphase : ∀ n ∈ annularCutoffModes M, ‖modePhase n‖ ≤ N)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hsupport : ∃ K : Set Space, IsCompact K ∧ ∀ t ∈ Icc 0 duration,
      ContDiff ℝ 1 (Ψ t) ∧ tsupport (Ψ t) ⊆ K)
    (hcore : ∀ t ∈ Icc 0 duration, ∀ y ∈ tsupport (Ψ t), ‖e t y‖ ≤ R)
    (htest : ∀ t ∈ Icc 0 duration, (∫ y, (‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖)) ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 duration)
    (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t))) :
    ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ≤
      (scale : ℝ) *
        (((scale : ℝ)⁻¹ ^ 3 * E ^ 3 * N + (scale : ℝ)⁻¹ ^ 2 * E ^ 2 *
          (2 + (scale : ℝ)⁻¹ * N * R)) * L *
          Real.sqrt (∑ z ∈ affineResidualInputPairs M S,
            (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹)) * Real.sqrt duration := by
  let a : ℝ := scale
  let W := ∑ z ∈ affineResidualInputPairs M S,
    (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹
  let C := (a⁻¹ ^ 3 * E ^ 3 * N + a⁻¹ ^ 2 * E ^ 2 * (2 + a⁻¹ * N * R)) * L * Real.sqrt W
  let A := a ^ 2 * C
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨K, hK, hsmooth⟩ := hsupport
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
      exact norm_finiteAffineResidualSourceTest_le_scaled ha hE hR hN hL S hS hphase (e τ)
        (hframe τ hτ).1 (hframe τ hτ).2 (center τ) (hsmooth τ hτ).1 hΨc
        (hcore τ hτ) (htest τ hτ)
    dsimp only [A, a]
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left hsource (sq_nonneg _)
  by_cases htzero : t = 0
  · subst t
    have hzero : ownershipTimeMeasure origin (physicalTime scale origin 0) = 0 := by simp [physicalTime, ownershipTimeMeasure]
    rw [Lp.norm_toLp, hzero]
    simp
    positivity
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htzero)
    have hlength : physicalTime scale origin t - origin ≤ a⁻¹ ^ 2 * duration := by
      dsimp only [physicalTime, a]
      nlinarith [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg ((scale : ℝ)⁻¹))]
    have hstart : origin < physicalTime scale origin t := by
      dsimp only [physicalTime]
      have hpos := mul_pos (sq_pos_of_pos (inv_pos.mpr ha)) htpos
      linarith
    have hae : ∀ᵐ q ∂ownershipTimeMeasure origin (physicalTime scale origin t),
        ‖(((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ≤ A := by
      filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc origin (physicalTime scale origin t)) from measurableSet_Ioc)] with q hq
      exact hpoint q hq
    have hsqrt : Real.sqrt (physicalTime scale origin t - origin) ≤ a⁻¹ * Real.sqrt duration := by
      calc
        _ ≤ Real.sqrt (a⁻¹ ^ 2 * duration) := Real.sqrt_le_sqrt hlength
        _ = a⁻¹ * Real.sqrt duration := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ha.le)]
    have hLp := (norm_toLp_annularSource_le hstart hA hg hae).trans (mul_le_mul_of_nonneg_left hsqrt hA)
    change _ ≤ a * C * Real.sqrt duration
    calc
      _ ≤ A * (a⁻¹ * Real.sqrt duration) := hLp
      _ = a * C * Real.sqrt duration := by dsimp only [A]; field_simp [ha.ne'] <;> ring

end NavierStokes
