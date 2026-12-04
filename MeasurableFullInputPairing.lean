import FourierDetectorContinuity

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- A finite Fourier pairing with continuous coefficients and a bounded
    measurable detector is integrable on the compact interval. -/
theorem integrableOn_fourierOutputPairing_of_measurable
    {l b K : ℝ} (S : Finset WaveVector)
    (a G : ℝ → WaveVector → ComplexVelocity)
    (ha : ∀ k ∈ S, ContinuousOn (fun t => a t k) (Icc l b))
    (hGmeas : ∀ k ∈ S, AEStronglyMeasurable (fun t => G t k) (volume.restrict (Ioc l b)))
    (hG : ∀ᵐ t ∂volume.restrict (Ioc l b), (∑ k ∈ S, ‖G t k‖) ≤ K) :
    IntegrableOn (fun t => fourierOutputPairing S (a t) (G t)) (Ioc l b) := by
  let μ := volume.restrict (Ioc l b)
  let Q (t : ℝ) := ∑ k ∈ S, 3 * ‖a t k‖
  have hQ : ContinuousOn Q (Icc l b) := continuousOn_finset_sum _ fun k hk => (ha k hk).norm.const_mul 3
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
  let D := max 0 C
  have hD : 0 ≤ D := le_max_left _ _
  have hQbound (t : ℝ) (ht : t ∈ Icc l b) : Q t ≤ D :=
    (le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hC t ht)).trans (le_max_right _ _)
  have hcoeff (t : ℝ) (ht : t ∈ Icc l b) (k : WaveVector) (hk : k ∈ S) : 3 * ‖a t k‖ ≤ D :=
    (Finset.single_le_sum (fun j _ => mul_nonneg (by norm_num) (norm_nonneg (a t j))) hk).trans (hQbound t ht)
  have hameas (k : WaveVector) (hk : k ∈ S) : AEStronglyMeasurable (fun t => a t k) μ :=
    ((ha k hk).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hpairMeas : AEStronglyMeasurable (fun t => fourierOutputPairing S (a t) (G t)) μ := by
    have hterm (k : WaveVector) (hk : k ∈ S) (i : Fin 3) : AEStronglyMeasurable
        (fun t => a t k i * conj (G t k i)) μ :=
      ((continuous_apply i).comp_aestronglyMeasurable (hameas k hk)).mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable ((continuous_apply i).comp_aestronglyMeasurable (hGmeas k hk)))
    have hmode (k : WaveVector) (hk : k ∈ S) : AEStronglyMeasurable
        (fun t => ∑ i : Fin 3, a t k i * conj (G t k i)) μ := by
      simpa only [Finset.sum_apply] using Finset.aestronglyMeasurable_sum Finset.univ (fun i _ => hterm k hk i)
    have hsum := Finset.aestronglyMeasurable_sum S hmode
    change AEStronglyMeasurable (fun t => ∑ k ∈ S, ∑ i : Fin 3, a t k i * conj (G t k i)) μ
    convert hsum using 1
    ext t
    simp only [Finset.sum_apply]
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hbound : ∀ᵐ t ∂μ, ‖fourierOutputPairing S (a t) (G t)‖ ≤ D * K := by
    filter_upwards [hG, ae_restrict_mem (show MeasurableSet (Ioc l b) from measurableSet_Ioc)] with t ht htI
    calc
      _ ≤ ∑ k ∈ S, 3 * (‖a t k‖ * ‖G t k‖) := norm_fourierOutputPairing_le_sum (a t) (G t)
      _ ≤ ∑ k ∈ S, D * ‖G t k‖ := by
        apply Finset.sum_le_sum
        intro k hk
        have h := mul_le_mul_of_nonneg_right (hcoeff t (Ioc_subset_Icc_self htI) k hk) (norm_nonneg (G t k))
        nlinarith only [h]
      _ = D * ∑ k ∈ S, ‖G t k‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ D * K := mul_le_mul_of_nonneg_left ht hD
  exact (integrable_const (D * K)).mono' hpairMeas hbound

set_option maxHeartbeats 8000000 in
/-- The full periodic convection pairing is integrable for the same
    bounded measurable detectors as the high-input pairing. -/
theorem SolvesOn.integrableOn_normalizedConvectionPairing_of_measurable
    {T ν scale origin r s K : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : scale ≠ 0)
    (hr : 0 ≤ r) (hs : s < T) (S : Finset WaveVector)
    (G : ℝ → WaveVector → ComplexVelocity)
    (hmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => G τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K) :
    IntegrableOn (normalizedConvectionPairing S scale origin u G)
      (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)) := by
  let l := normalizedTime scale origin r
  let b := normalizedTime scale origin s
  let J := Icc l b
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs k
  have htime : Continuous (physicalTime scale origin) := by unfold physicalTime; fun_prop
  have hmap : MapsTo (physicalTime scale origin) J (Icc 0 s) := fun τ hτ =>
    ⟨hr.trans ((physicalTime_normalizedTime hscale origin r).symm.trans_le
        (physicalTime_monotone scale origin hτ.1)),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale origin s)⟩
  have hfull (k : WaveVector) : ContinuousOn
      (fun τ => fullProjectedConvection (c (physicalTime scale origin τ)) (c (physicalTime scale origin τ)) k) J :=
    ((smooth_lerayMode k).continuous.comp_continuousOn (continuousOn_fullConvection hdec hdec hc hc k)).comp
      htime.continuousOn hmap
  exact integrableOn_fourierOutputPairing_of_measurable S
    (fun τ => fullProjectedConvection (c (physicalTime scale origin τ)) (c (physicalTime scale origin τ)))
    G (fun k _ => hfull k) hmeas hG

end NavierStokes
