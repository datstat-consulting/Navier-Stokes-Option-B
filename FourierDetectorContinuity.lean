import HighRatioPayment
import RegularPrefixFourier
import TerminalFourier

/-!
# Continuous finite Fourier detectors on regular time intervals

The input cutoff depends only on the frequency labels. Uniform Fourier
decay on a compact regular prefix therefore also dominates the restricted
convection sum.
-/

open MeasureTheory Set
open scoped ComplexConjugate ContDiff

namespace NavierStokes

private theorem continuousOn_highInputConvection {J : Type*} [TopologicalSpace J] {I : Set J}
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

private theorem continuousOn_fourierOutputPairing {J : Type*} [TopologicalSpace J] {I : Set J}
    {S : Finset WaveVector} {a z : J → WaveVector → ComplexVelocity}
    (ha : ∀ k ∈ S, ContinuousOn (fun t => a t k) I)
    (hz : ∀ k ∈ S, ContinuousOn (fun t => z t k) I) :
    ContinuousOn (fun t => fourierOutputPairing S (a t) (z t)) I := by
  unfold fourierOutputPairing
  exact continuousOn_finset_sum _ fun k hk => continuousOn_finset_sum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn (ha k hk)).mul
      (Complex.conjCLE.continuous.comp_continuousOn ((continuous_apply i).comp_continuousOn (hz k hk)))

/-- A finite detector continuous on the normalized compact interval has both of the
    integrability properties used by the high-input payment and retention estimates. -/
theorem SolvesOn.integrableOn_normalizedConvectionPairings {T ν scale origin r s ratio : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : scale ≠ 0) (hr : 0 ≤ r) (hs : s < T) (S : Finset WaveVector)
    (G : ℝ → WaveVector → ComplexVelocity) :
    let l := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    (∀ k ∈ S, ContinuousOn (fun τ => G τ k) (Icc l b)) →
    IntegrableOn (normalizedConvectionPairing S scale origin u G) (Ioc l b) ∧
    IntegrableOn (normalizedHighInputPairing S scale origin ratio u G) (Ioc l b) := by
  intro l b hG
  let J := Icc l b
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs k
  have htime : Continuous (physicalTime scale origin) := by
    unfold physicalTime
    fun_prop
  have hmap : MapsTo (physicalTime scale origin) J (Icc 0 s) := fun τ hτ =>
    ⟨hr.trans ((physicalTime_normalizedTime hscale origin r).symm.trans_le
        (physicalTime_monotone scale origin hτ.1)),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale origin s)⟩
  have hfull (k : WaveVector) : ContinuousOn (fun t => fullProjectedConvection (c t) (c t) k) (Icc 0 s) :=
    (smooth_lerayMode k).continuous.comp_continuousOn (continuousOn_fullConvection hdec hdec hc hc k)
  have hhigh (k : WaveVector) := continuousOn_highInputConvection hdec hc (ratio * scale) k
  have hF : ContinuousOn (normalizedConvectionPairing S scale origin u G) J :=
    continuousOn_fourierOutputPairing (fun k _ => (hfull k).comp htime.continuousOn hmap) hG
  have hH : ContinuousOn (normalizedHighInputPairing S scale origin ratio u G) J :=
    continuousOn_fourierOutputPairing (fun k _ => (hhigh k).comp htime.continuousOn hmap) hG
  exact ⟨(hF.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self,
    (hH.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self⟩

end NavierStokes
