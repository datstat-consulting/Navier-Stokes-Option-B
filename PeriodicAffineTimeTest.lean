import PeriodicAffineTerminalQueue
import PeriodicAffineSourceRegistry

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "EndSpace" => (Space →L[ℝ] Space)

private theorem continuousOn_timeLift {I : Set ℝ} {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : ContinuousOn f I) :
    ContinuousOn (fun z : ℝ × Space => f z.1) (I ×ˢ (univ : Set Space)) :=
  hf.comp continuous_fst.continuousOn (fun _ hz => hz.1)

/-- The affine low-source receiver is jointly continuous for a moving
    test whose spatial derivative is jointly continuous. -/
theorem continuousOn_parabolicAffineMovingReceiver_of_data {I : Set ℝ}
    (a : ℝ) (U : ℝ → Space → Space) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    (hU : ContinuousOn (fun z : ℝ × Space => U z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hA : ContinuousOn (fun t => fderiv ℝ (U t) (center t)) I)
    (Ψ : ℝ → Space → Space)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (I ×ˢ (univ : Set Space))) :
    ContinuousOn (fun z : ℝ × Space =>
      parabolicAffineLowReceiver a (e z.1) (U z.1) (center z.1) (Ψ z.1) z.2)
      (I ×ˢ (univ : Set Space)) := by
  let J := I ×ˢ (univ : Set Space)
  let B (t : ℝ) : EndSpace := a⁻¹ • (e t).toContinuousLinearMap
  let X (z : ℝ × Space) := center z.1 + B z.1 z.2
  have hUapply (Y : ℝ × Space → Space) (hY : ContinuousOn Y J) :
      ContinuousOn (fun z : ℝ × Space => U z.1 (Y z)) J :=
    hU.comp (continuous_fst.continuousOn.prodMk hY) (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hE : ContinuousOn (fun z : ℝ × Space => (e z.1).toContinuousLinearMap) J := continuousOn_timeLift he
  have hEi : ContinuousOn (fun z : ℝ × Space => (e z.1).symm.toContinuousLinearMap) J :=
    continuousOn_timeLift (continuousOn_affineFrame_inverse he)
  have hB : ContinuousOn (fun z : ℝ × Space => B z.1 z.2) J :=
    (continuousOn_timeLift (he.const_smul a⁻¹)).clm_apply continuous_snd.continuousOn
  have hx : ContinuousOn X J := (continuousOn_timeLift hc).add hB
  have hv : ContinuousOn (fun z : ℝ × Space => parabolicAffineRemainderDrift a (e z.1) (U z.1) (center z.1) z.2) J := by
    have hR : ContinuousOn (fun z : ℝ × Space =>
        spatialAffineRemainder (U z.1) (center z.1) (B z.1 z.2)) J :=
      ((hUapply X hx).sub (hUapply (fun z => center z.1) (continuousOn_timeLift hc))).sub
        ((continuousOn_timeLift hA).clm_apply hB)
    exact (hEi.clm_apply hR).const_smul a⁻¹
  have htest : ContinuousOn (fun z : ℝ × Space =>
      parabolicAffineLowAdjoint a (e z.1) (U z.1) (center z.1) (Ψ z.1) z.2) J := by
    have hL := (hEi.clm_apply ((continuousOn_timeLift hA).clm_apply (hE.clm_apply hΨ))).const_smul (a⁻¹ ^ 2)
    exact hL.add (hDΨ.clm_apply hv)
  exact (continuousOn_timeLift (he.const_smul a⁻¹)).clm_apply htest

set_option maxHeartbeats 1000000 in
/-- Along a regular periodic solution, a moving compact chart test has a
    jointly continuous affine receiver. -/
theorem SolvesOn.continuousOn_parabolicAffineMovingReceiver {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s)
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s))
    (Ψ : ℝ → Space → Space)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) ((Icc r s) ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) ((Icc r s) ×ˢ (univ : Set Space))) :
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))
    ContinuousOn (fun z : ℝ × Space =>
      parabolicAffineLowReceiver scale (e z.1) (U z.1) (center z.1) (Ψ z.1) z.2)
      ((Icc r s) ×ˢ (univ : Set Space)) := by
  intro U
  let I := Icc r s
  let J := I ×ˢ (univ : Set Space)
  let clock := physicalTime scale origin
  let coeff (t : ℝ) := velocityFourierCoeff (fun x => u (x, clock t))
  have hs₀ : clock s ∈ Ico 0 T := hclock ⟨hrs, le_rfl⟩
  have hclock' : MapsTo clock I (Icc 0 (clock s)) := by
    intro t ht
    exact ⟨(hclock ht).1, add_le_add (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) le_rfl⟩
  have hclk : ContinuousOn clock I := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  have hcoeff (k : WaveVector) (j : Fin 3) : ContinuousOn (fun t => coeff t k j) I :=
    (continuous_apply j).comp_continuousOn ((hu.continuousOn_velocityFourierCoeff hs₀.2 k).comp hclk hclock')
  have hU : ContinuousOn (fun z : ℝ × Space => U z.1 z.2) J := by
    change ContinuousOn (fun z : ℝ × Space => fun j : Fin 3 =>
      (∑ k ∈ annularCutoffModes M, coeff z.1 k j * modeCharacter k z.2).re) J
    apply continuousOn_pi.mpr
    intro j
    apply Complex.continuous_re.comp_continuousOn
    exact continuousOn_finset_sum _ fun k _ => (continuousOn_timeLift (hcoeff k j)).mul
      (((smooth_modeCharacter k).continuous.comp continuous_snd).continuousOn)
  have hA : ContinuousOn (fun t => fderiv ℝ (U t) (center t)) I :=
    hu.continuousOn_periodicLowFrequencyStrain hν hM hrs scale center hclock hc
  exact continuousOn_parabolicAffineMovingReceiver_of_data scale U center e hc he hU hA Ψ hΨ hDΨ

/-- The signed affine low-source trace for a time-dependent spatial test. -/
noncomputable def parabolicAffineMovingLowSourceTrace (scale : ℝˣ) (origin M : ℝ) (u : Velocity)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (t : ℝ) : ℝ :=
  parabolicAffineLowSourceTrace scale origin M u center e (Ψ t) t

set_option maxHeartbeats 1000000 in
/-- The moving-test source trace is continuous when the tests share one
    compact support and have jointly continuous spatial derivatives. -/
theorem SolvesOn.continuousOn_parabolicAffineMovingLowSourceTrace {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s))
    (Ψ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ t ∈ Icc r s, ContDiff ℝ 1 (Ψ t))
    (hΨsupport : ∀ t ∈ Icc r s, tsupport (Ψ t) ⊆ K)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) ((Icc r s) ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) ((Icc r s) ×ˢ (univ : Set Space))) :
    ContinuousOn (parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ) (Icc r s) := by
  let I := Icc r s
  let J := I ×ˢ (univ : Set Space)
  let a : ℝ := scale
  let clock := physicalTime scale origin
  let w (t : ℝ) (x : Space) := u (x, clock t)
  let U (t : ℝ) := periodicLowFrequencyVelocity M (w t)
  let B (t : ℝ) : EndSpace := a⁻¹ • (e t).toContinuousLinearMap
  let Φ (t : ℝ) := parabolicAffineLowReceiver a (e t) (U t) (center t) (Ψ t)
  let Y (z : ℝ × Space) : Spacetime := (B z.1 z.2 + center z.1, clock z.1)
  let f (t : ℝ) (y : Space) := dotVelocity (Φ t y) (u (Y (t, y)))
  have hΦ : ContinuousOn (fun z : ℝ × Space => Φ z.1 z.2) J :=
    hu.continuousOn_parabolicAffineMovingReceiver hν hM hrs scale center e hclock hc he Ψ hΨ hDΨ
  have hclockc : ContinuousOn clock I := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  have hB : ContinuousOn (fun z : ℝ × Space => B z.1 z.2) J :=
    (continuousOn_timeLift (he.const_smul a⁻¹)).clm_apply continuous_snd.continuousOn
  have hY : ContinuousOn Y J := (hB.add (continuousOn_timeLift hc)).prodMk (continuousOn_timeLift hclockc)
  have hYmap : MapsTo Y J (before T) := fun z hz => (mem_before _ _).mpr (hclock hz.1)
  have hV : ContinuousOn (fun z : ℝ × Space => u (Y z)) J := hu.velocitySmooth.continuousOn.comp hY hYmap
  have hf : ContinuousOn f.uncurry J := by
    change ContinuousOn (fun z : ℝ × Space => ∑ i : Fin 3, Φ z.1 z.2 i * u (Y z) i) J
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hΦ).mul ((continuous_apply i).comp_continuousOn hV)
  have hfs (t : ℝ) (y : Space) (ht : t ∈ I) (hy : y ∉ K) : f t y = 0 := by
    have hy' : y ∉ tsupport (Ψ t) := fun h => hy (hΨsupport t ht h)
    have hzero : parabolicAffineLowAdjoint a (e t) (U t) (center t) (Ψ t) y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy' (tsupport_parabolicAffineLowAdjoint_subset a (e t) (U t) (center t) (Ψ t) h))
    simp [f, Φ, parabolicAffineLowReceiver, hzero, dotVelocity]
  have hInt : ContinuousOn (fun t => ∫ y, f t y) I := continuousOn_integral_of_compact_support hK hf hfs
  apply hInt.congr
  intro t ht
  have hU : ContDiff ℝ 1 (U t) := (smooth_periodicLowFrequencyVelocity M (w t)).of_le (by simp)
  have hΨc : HasCompactSupport (Ψ t) := hK.of_isClosed_subset (isClosed_tsupport _) (hΨsupport t ht)
  exact integral_parabolicAffineLowSource_eq_receiver scale (e t)
    (hu.smoothPeriodicSolenoidal_slice (hclock ht)) hU (hu.periodicLowFrequencyVelocity_divergence_zero (hclock ht))
    (hΨsmooth t ht) hΨc (center t)

end NavierStokes
