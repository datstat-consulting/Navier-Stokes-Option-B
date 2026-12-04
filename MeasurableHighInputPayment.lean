import ShellwisePayment

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff

namespace NavierStokes

private theorem continuousOn_highInputConvection_for_measure {J : Type*} [TopologicalSpace J] {I : Set J}
    {a : J → WaveVector → ComplexVelocity} (ha : UniformFourierDecayOn I a)
    (hc : ∀ k, ContinuousOn (fun t => a t k) I) (R : ℝ) (k : WaveVector) :
    ContinuousOn (fun t => highInputConvection R (a t) k) I := by
  obtain ⟨g, hg, hdom⟩ := ha.convectionSummand_majorant ha k
  have hterm (l : WaveVector) : ContinuousOn (fun t => highInputSummand R (a t) k l) I := by
    by_cases hl : R < frequencyMagnitude l ∨ R < frequencyMagnitude (k - l)
    · simpa only [highInputSummand, if_pos hl] using continuousOn_convectionSummand hc hc k l
    · simpa only [highInputSummand, if_neg hl] using
        (continuousOn_const : ContinuousOn (fun _ : J => (0 : ComplexVelocity)) I)
  have hnorm (l : WaveVector) (t : J) (ht : t ∈ I) : ‖highInputSummand R (a t) k l‖ ≤ g l := by
    unfold highInputSummand
    split
    · exact hdom t ht l
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hdom t ht l)
  exact (smooth_lerayMode k).continuous.comp_continuousOn
    ((continuousOn_tsum hterm hg hnorm).const_smul frequencyUnit)

set_option maxHeartbeats 10000000 in
/-- A bounded measurable output detector yields an integrable high-input
    pairing on a regular normalized interval. -/
theorem SolvesOn.integrableOn_normalizedHighInputPairing_of_measurable
    {T ν scale origin r s ratio B K : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale) (hratio : 0 < ratio)
    (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (base : Space) (S : Finset WaveVector) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
    (G : ℝ → WaveVector → ComplexVelocity)
    (hmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => G τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K) :
    IntegrableOn (normalizedHighInputPairing S scale origin ratio u G)
      (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)) := by
  let l := normalizedTime scale origin r
  let b := normalizedTime scale origin s
  let I := Ioc l b
  let J := Icc l b
  let μ := volume.restrict I
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs k
  have htime : Continuous (physicalTime scale origin) := by unfold physicalTime; fun_prop
  have hmap : MapsTo (physicalTime scale origin) J (Icc 0 s) := fun τ hτ =>
    ⟨hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
        (physicalTime_monotone scale origin hτ.1)),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hhigh (k : WaveVector) : ContinuousOn
      (fun τ => highInputConvection (ratio * scale) (c (physicalTime scale origin τ)) k) J :=
    (continuousOn_highInputConvection_for_measure hdec hc (ratio * scale) k).comp htime.continuousOn hmap
  have hcoeff (k : WaveVector) (hk : k ∈ S) : AEStronglyMeasurable
      (fun τ => highInputConvection (ratio * scale) (c (physicalTime scale origin τ)) k) μ := by
    apply ((hhigh k).aestronglyMeasurable measurableSet_Icc).mono_measure
    exact Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  have hmeasPair : AEStronglyMeasurable (normalizedHighInputPairing S scale origin ratio u G) μ := by
    change AEStronglyMeasurable (fun τ => ∑ k ∈ S, ∑ i : Fin 3,
      (highInputConvection (ratio * scale) (c (physicalTime scale origin τ)) k i) * conj (G τ k i)) μ
    have hterm (k : WaveVector) (hk : k ∈ S) (i : Fin 3) : AEStronglyMeasurable
        (fun τ => highInputConvection (ratio * scale) (c (physicalTime scale origin τ)) k i * conj (G τ k i)) μ :=
      ((continuous_apply i).comp_aestronglyMeasurable (hcoeff k hk)).mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable ((continuous_apply i).comp_aestronglyMeasurable (hmeas k hk)))
    have hmode (k : WaveVector) (hk : k ∈ S) : AEStronglyMeasurable
        (fun τ => ∑ i : Fin 3, highInputConvection (ratio * scale) (c (physicalTime scale origin τ)) k i * conj (G τ k i)) μ := by
      simpa only [Finset.sum_apply] using Finset.aestronglyMeasurable_sum Finset.univ (fun i _ => hterm k hk i)
    have hsum := Finset.aestronglyMeasurable_sum S hmode
    convert hsum using 1
    ext τ
    simp only [Finset.sum_apply]
  let D := normalizedGradientIntegral scale origin base (fun _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  let C := 144 * B * K / ratio ^ 2
  have hD := normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth hscale hr hrs hs base (fun _ => 0)
  apply (hD.const_mul C).mono' hmeasPair
  filter_upwards [hG, ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hGτ hτ
  exact norm_normalizedHighInputPairing_le hu hscale hratio hB hsep S hS G
    (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) hGτ base

/-- At the paper's power cutoff, a charged high-input pairing gives a
    fixed physical payment even for a bounded measurable output test. -/
theorem SolvesOn.physical_payment_of_measurable_highInput_charge
    {T ν scale origin r s B K C d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 1 ≤ scale)
    (hB : 0 < B) (hK : 0 < K) (hC : 2 * B ≤ C)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (hmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => G τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K)
    (hcharge : d ≤ ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedHighInputPairing S scale origin (C * Real.sqrt scale) u G τ‖) :
    ν * d * C ^ 2 / (144 * B * K) ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal := by
  let ratio := C * Real.sqrt scale
  have hscale0 : 0 < scale := zero_lt_one.trans_le hscale
  have hC0 : 0 < C := (mul_pos (by norm_num : 0 < (2 : ℝ)) hB).trans_le hC
  have hsqrt : 1 ≤ Real.sqrt scale := (Real.le_sqrt zero_le_one hscale0.le).mpr (by simpa using hscale)
  have hratio : 0 < ratio := mul_pos hC0 (Real.sqrt_pos.mpr hscale0)
  have hsep : 2 * B ≤ ratio := hC.trans (le_mul_of_one_le_right hC0.le hsqrt)
  have hI := hu.integrableOn_normalizedHighInputPairing_of_measurable hscale0 hratio hB.le hsep
    hr hrs hs base S hS G hmeas hG
  have hpay := amplified_payment_of_highInput_charge hu hν hscale0 hratio hB hsep hK hr hrs hs base S hS G hI hG hcharge
  change (ν * d * ratio ^ 2 / (144 * B * K)) * scale⁻¹ ≤ _ at hpay
  have heq : (ν * d * ratio ^ 2 / (144 * B * K)) * scale⁻¹ = ν * d * C ^ 2 / (144 * B * K) := by
    dsimp only [ratio]
    rw [mul_pow, Real.sq_sqrt hscale0.le]
    field_simp [hscale0.ne']
    <;> ring
  simpa only [heq] using hpay

end NavierStokes
