import PeriodicAffineTaylorFamilyParent
import PeriodicAffineSourceUniformHorizon

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 3500000 in
/-- A root threshold fixed before the terminal prefix gives a Fourier
    cutoff uniformly for the stated family of moving tests on that prefix. -/
theorem SolvesOn.exists_recurrent_affineMoving_cutoff_uniform_horizon
    {T ν t₀ r s θ R E L ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht₀ : t₀ ∈ Ico 0 T) (hrs : r ≤ s)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ b < T, ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ ε ∧
      ∀ origin : ℝ, MapsTo (physicalTime scale origin) (Icc r s) (Icc 0 b) →
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) (a⁻¹ ^ 2) center e (Icc r s) →
        (∀ t ∈ Icc r s, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ (Ψ : ℝ → Space → Space) (K : Set Space), IsCompact K →
        (∀ t ∈ Icc r s, ContDiff ℝ 1 (Ψ t)) →
        (∀ t ∈ Icc r s, tsupport (Ψ t) ⊆ K) →
        ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) ((Icc r s) ×ˢ (univ : Set Space)) →
        ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) ((Icc r s) ×ˢ (univ : Set Space)) →
        (∀ t ∈ Icc r s, ∀ y ∈ tsupport (Ψ t), ‖e t y‖ ≤ R) →
        (∀ t ∈ Icc r s, (∫ y, (‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖)) ≤ L) →
      ∀ q ∈ Icc r s,
        |(∫ t in r..q, parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ t) -
          (∫ t in r..q, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t)| ≤ ε := by
  classical
  let η := ε / (1 + (s - r))
  have hlen : 0 ≤ s - r := sub_nonneg.mpr hrs
  have hden : 0 < 1 + (s - r) := by positivity
  have hη : 0 < η := div_pos hε hden
  have hηε : η ≤ ε := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg hε.le hlen]
  obtain ⟨Λ, hΛ, hprefix⟩ := hu.exists_recurrent_affineLow_cutoff_uniform_horizon (R := R) hν.le ht₀
    hθ₁ hθ₂ hE hL hη
  refine ⟨Λ, hΛ, ?_⟩
  intro b hb
  obtain ⟨S₀, hcut⟩ := hprefix b hb
  let S := S₀.erase 0
  refine ⟨S, Finset.notMem_erase _ _, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, htest⟩ := hcut scale hscale
  refine ⟨hreset.trans hηε, ?_⟩
  intro origin hclock center e hchart hE' Ψ K hK hΨsmooth hΨsupport hΨ hDΨ hcore hL' q hq
  have hM : 1 ≤ M := Real.one_le_rpow (hΛ.trans hscale) (by linarith)
  have hclock' : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T) := fun t ht =>
    ⟨(hclock ht).1, (hclock ht).2.trans_lt hb⟩
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  let f := parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ
  let g := parabolicAffineMovingLowFourierTrace S₀ scale origin M u center e Ψ
  have hf : ContinuousOn f (Icc r s) :=
    hu.continuousOn_parabolicAffineMovingLowSourceTrace hν.le hM hrs scale center e hclock' hc he
      Ψ K hK hΨsmooth hΨsupport hΨ hDΨ
  have hg : ContinuousOn g (Icc r s) :=
    hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hrs S₀ scale center e hclock' hc he
      Ψ K hK hΨsupport hΨ hDΨ
  have hIq : Icc r q ⊆ Icc r s := Icc_subset_Icc_right hq.2
  have hfi : IntervalIntegrable f volume r q := (hf.mono hIq).intervalIntegrable_of_Icc hq.1
  have hgi : IntervalIntegrable g volume r q := (hg.mono hIq).intervalIntegrable_of_Icc hq.1
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : ‖f t - g t‖ ≤ η := by
    have ht' := hIq ht
    have hcompact : HasCompactSupport (Ψ t) := hK.of_isClosed_subset (isClosed_tsupport _) (hΨsupport t ht')
    rw [Real.norm_eq_abs]
    exact htest (physicalTime scale origin t) (hclock ht') (e t) (hE' t ht').1 (hE' t ht').2
      (center t) (Ψ t) (hΨsmooth t ht') hcompact (hcore t ht') (hL' t ht')
  have htruncate : |(∫ t in r..q, f t) - (∫ t in r..q, g t)| ≤ ε := by
    rw [← intervalIntegral.integral_sub hfi hgi, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ t in r..q, ‖f t - g t‖ := intervalIntegral.norm_integral_le_integral_norm hq.1
      _ ≤ ∫ _t in r..q, η :=
        intervalIntegral.integral_mono_on hq.1 (hfi.sub hgi).norm (intervalIntegrable_const) hpoint
      _ ≤ ε := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [η]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hden).mpr
        nlinarith only [mul_le_mul_of_nonneg_right (sub_le_sub_right hq.2 r) hε.le, hε.le]
  have heq : (∫ t in r..q, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t) =
      ∫ t in r..q, g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hq.1] at ht
    exact hu.affineLowFourierTrace_erase_zero hν hmean S₀ scale center e (Ψ t) (hclock' (hIq ht))
  rw [heq]
  exact htruncate

end NavierStokes
