import PeriodicAffineChartContinuation
import Mathlib.Analysis.ODE.Gronwall

open Set

namespace NavierStokes

local notation "EndSpace" => (Space →L[ℝ] Space)

private theorem norm_le_terminal_exponential_of_norm_deriv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b K : ℝ} {f df : ℝ → E}
    (hDeriv : ∀ t ∈ Icc a b, HasDerivWithinAt f (df t) (Icc a b) t)
    (hRate : ∀ t ∈ Icc a b, ‖df t‖ ≤ K * ‖f t‖) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ ‖f b‖ * Real.exp (K * (b - t)) := by
  let rev (t : ℝ) := b - t
  let I := Icc 0 (b - a)
  let g := f ∘ rev
  let dg (t : ℝ) := -df (rev t)
  have hRev : MapsTo rev I (Icc a b) := fun t ht =>
    ⟨by dsimp only [rev]; linarith only [ht.2], sub_le_self _ ht.1⟩
  have hDRev (t : ℝ) : HasDerivWithinAt rev (-1) I t := by
    simpa only [rev, zero_sub] using ((hasDerivAt_const t b).sub (hasDerivAt_id t)).hasDerivWithinAt
  have hG (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt g (dg t) I t := by
    simpa only [g, dg, neg_one_smul] using (hDeriv (rev t) (hRev ht)).scomp t (hDRev t) hRev
  have hG₀ : ‖g 0‖ ≤ ‖f b‖ := by simp only [g, Function.comp_def, rev, sub_zero, le_refl]
  have hGD (t : ℝ) (ht : t ∈ Ico 0 (b - a)) : HasDerivWithinAt g (dg t) (Ici t) t :=
    (hG t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hRate' (t : ℝ) (ht : t ∈ Ico 0 (b - a)) : ‖dg t‖ ≤ K * ‖g t‖ + 0 := by
    simpa only [dg, g, Function.comp_def, norm_neg, add_zero] using hRate (rev t) (hRev (Ico_subset_Icc_self ht))
  intro t ht
  have hMem : b - t ∈ I := ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 _⟩
  have hNorm := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := dg)
    (fun t ht => (hG t ht).continuousWithinAt) hGD hG₀ hRate' (b - t) hMem
  have hRevRev : rev (b - t) = t := sub_sub_cancel _ _
  have hGron : gronwallBound ‖f b‖ K 0 (b - t) = ‖f b‖ * Real.exp (K * (b - t)) := by
    by_cases hK : K = 0 <;> simp [gronwallBound, hK]
  simpa only [g, Function.comp_def, hRevRev, sub_zero, hGron] using hNorm

set_option maxHeartbeats 1400000 in
/-- A uniform bound on the physical low strain controls both affine
    frame norms backwards from their prescribed terminal values. -/
theorem SolvesOn.norm_periodicLowFrequency_affineFrame_le_terminal_exp
    {T ν M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) :
    ∃ B ≥ (1 : ℝ), ∀ {origin a b : ℝ}, ∀ (scale : ℝˣ),
      let clock := physicalTime scale origin
      let U (t : ℝ) := periodicLowFrequencyVelocity M (fun y => u (y, clock t))
      let σ := (scale : ℝ)⁻¹ ^ 2
      MapsTo clock (Icc a b) (Ico 0 T) →
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
      SolvesAffineChartOn U σ center F (Icc a b) →
      ∀ t ∈ Icc a b,
        ‖(F t).toContinuousLinearMap‖ ≤ ‖(F b).toContinuousLinearMap‖ * Real.exp (σ * B * (b - t)) ∧
        ‖(F t).symm.toContinuousLinearMap‖ ≤ ‖(F b).symm.toContinuousLinearMap‖ * Real.exp (σ * B * (b - t)) := by
  obtain ⟨B, hB, hLow⟩ := hu.exists_periodicLowFrequencyVelocity_lipschitz_bounds hν hM
  refine ⟨B, hB, ?_⟩
  intro origin a b scale clock U σ hClock center F hChart
  let A (t : ℝ) := fderiv ℝ (U t) (center t)
  let G (t : ℝ) := (F t).toContinuousLinearMap
  let Ginv (t : ℝ) := (F t).symm.toContinuousLinearMap
  have hσ : 0 ≤ σ := sq_nonneg _
  have hA (t : ℝ) (ht : t ∈ Icc a b) : ‖A t‖ ≤ B := (hLow (clock t) (hClock ht) (center t) (center t)).2.1
  have hG (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt G (σ • (A t).comp (G t)) (Icc a b) t :=
    (hChart t ht).2
  have hId (t : ℝ) : (G t).comp (Ginv t) = ContinuousLinearMap.id ℝ Space := by
    apply ContinuousLinearMap.ext
    intro v
    exact (F t).apply_symm_apply v
  have hGinv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt Ginv (-(σ • (Ginv t).comp (A t))) (Icc a b) t := by
    have h := affineFrame_symm_hasDerivWithinAt (F := F) (hChart t ht).2
    change HasDerivWithinAt Ginv (-(Ginv t).comp ((σ • (A t).comp (G t)).comp (Ginv t))) (Icc a b) t at h
    simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_assoc, hId, ContinuousLinearMap.comp_id] using h
  have hRate (t : ℝ) (ht : t ∈ Icc a b) : ‖σ • (A t).comp (G t)‖ ≤ (σ * B) * ‖G t‖ := by
    rw [norm_smul, Real.norm_of_nonneg hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _))) hσ
  have hRateInv (t : ℝ) (ht : t ∈ Icc a b) : ‖-(σ • (Ginv t).comp (A t))‖ ≤ (σ * B) * ‖Ginv t‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hσ, mul_assoc, mul_comm B]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hA t ht) (norm_nonneg _))) hσ
  exact fun t ht => ⟨norm_le_terminal_exponential_of_norm_deriv_le hG hRate t ht,
    norm_le_terminal_exponential_of_norm_deriv_le hGinv hRateInv t ht⟩

#print axioms SolvesOn.norm_periodicLowFrequency_affineFrame_le_terminal_exp

end NavierStokes
