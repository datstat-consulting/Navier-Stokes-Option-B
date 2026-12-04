import PeriodicAffineSourceTest
import PeriodicAffineChartContinuation
import StoppingTree

/-!
# Residual traces on a regular affine chart

The source tested on a fixed chart core is continuous along the chart.
Its time integral gives a scalar test with a finite set of first upper
hits after lower resets.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "EndSpace" => (Space →L[ℝ] Space)

private theorem continuousOn_first {I : Set ℝ} {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : ContinuousOn f I) :
    ContinuousOn (fun p : ℝ × Space => f p.1) (I ×ˢ (univ : Set Space)) :=
  hf.comp continuous_fst.continuousOn (fun _ hp => hp.1)

set_option maxHeartbeats 1000000 in
private theorem continuousOn_parabolicAffineLowReceiver_of_data {I : Set ℝ}
    (a : ℝ) (U : ℝ → Space → Space) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    (hU : ContinuousOn (fun z : ℝ × Space => U z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hA : ContinuousOn (fun t => fderiv ℝ (U t) (center t)) I)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) :
    ContinuousOn (fun z : ℝ × Space => parabolicAffineLowReceiver a (e z.1) (U z.1) (center z.1) Ψ z.2)
      (I ×ˢ (univ : Set Space)) := by
  let J := I ×ˢ (univ : Set Space)
  let B (t : ℝ) : EndSpace := a⁻¹ • (e t).toContinuousLinearMap
  let X (z : ℝ × Space) := center z.1 + B z.1 z.2
  have hUapply (Y : ℝ × Space → Space) (hY : ContinuousOn Y J) :
      ContinuousOn (fun z : ℝ × Space => U z.1 (Y z)) J :=
    hU.comp (continuous_fst.continuousOn.prodMk hY) (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hE : ContinuousOn (fun z : ℝ × Space => (e z.1).toContinuousLinearMap) J := continuousOn_first he
  have hEi : ContinuousOn (fun z : ℝ × Space => (e z.1).symm.toContinuousLinearMap) J :=
    continuousOn_first (continuousOn_affineFrame_inverse he)
  have hB : ContinuousOn (fun z : ℝ × Space => B z.1 z.2) J :=
    (continuousOn_first (he.const_smul a⁻¹)).clm_apply continuous_snd.continuousOn
  have hx : ContinuousOn X J := (continuousOn_first hc).add hB
  have hv : ContinuousOn (fun z : ℝ × Space => parabolicAffineRemainderDrift a (e z.1) (U z.1) (center z.1) z.2) J := by
    have hR : ContinuousOn (fun z : ℝ × Space =>
        spatialAffineRemainder (U z.1) (center z.1) (B z.1 z.2)) J :=
      ((hUapply X hx).sub (hUapply (fun z => center z.1) (continuousOn_first hc))).sub
        ((continuousOn_first hA).clm_apply hB)
    exact (hEi.clm_apply hR).const_smul a⁻¹
  have htest : ContinuousOn (fun z : ℝ × Space => parabolicAffineLowAdjoint a (e z.1) (U z.1) (center z.1) Ψ z.2) J := by
    have hψ := hΨ.continuous.comp_continuousOn (continuous_snd.continuousOn (s := J))
    have hL := (hEi.clm_apply ((continuousOn_first hA).clm_apply (hE.clm_apply hψ))).const_smul (a⁻¹ ^ 2)
    have hD := (hΨ.continuous_fderiv one_ne_zero).comp_continuousOn (continuous_snd.continuousOn (s := J))
    exact hL.add (hD.clm_apply hv)
  exact (continuousOn_first (he.const_smul a⁻¹)).clm_apply htest

set_option maxHeartbeats 1000000 in
/-- The physical receiver for a fixed compact chart test is jointly
    continuous in normalized chart time and space. -/
theorem SolvesOn.continuousOn_parabolicAffineLowReceiver_uncurry {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s)
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s))
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) :
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))
    ContinuousOn (fun z : ℝ × Space => parabolicAffineLowReceiver scale (e z.1) (U z.1) (center z.1) Ψ z.2)
      ((Icc r s) ×ˢ (univ : Set Space)) := by
  intro U
  let I := Icc r s
  let J := I ×ˢ (univ : Set Space)
  let clock := physicalTime scale origin
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, clock t))
  have hs₀ : clock s ∈ Ico 0 T := hclock ⟨hrs, le_rfl⟩
  have hclock' : MapsTo clock I (Icc 0 (clock s)) := by
    intro t ht
    exact ⟨(hclock ht).1, add_le_add (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) le_rfl⟩
  have hclk : ContinuousOn clock I := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  have hcoeff (k : WaveVector) (j : Fin 3) : ContinuousOn (fun t => c t k j) I :=
    (continuous_apply j).comp_continuousOn ((hu.continuousOn_velocityFourierCoeff hs₀.2 k).comp hclk hclock')
  have hU : ContinuousOn (fun z : ℝ × Space => U z.1 z.2) J := by
    change ContinuousOn (fun z : ℝ × Space => fun j : Fin 3 =>
      (∑ k ∈ annularCutoffModes M, c z.1 k j * modeCharacter k z.2).re) J
    apply continuousOn_pi.mpr
    intro j
    apply Complex.continuous_re.comp_continuousOn
    exact continuousOn_finset_sum _ fun k _ => (continuousOn_first (hcoeff k j)).mul
      (((smooth_modeCharacter k).continuous.comp continuous_snd).continuousOn)
  have hA : ContinuousOn (fun t => fderiv ℝ (U t) (center t)) I :=
    hu.continuousOn_periodicLowFrequencyStrain hν hM hrs scale center hclock hc
  exact continuousOn_parabolicAffineLowReceiver_of_data scale U center e hc he hU hA hΨ

/-- The signed low-frequency source paired with a fixed chart test at
    normalized time `t`. -/
noncomputable def parabolicAffineLowSourceTrace (scale : ℝˣ) (origin M : ℝ) (u : Velocity)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : Space → Space) (t : ℝ) : ℝ :=
  let a : ℝ := scale
  let w (x : Space) := u (x, physicalTime scale origin t)
  let U := periodicLowFrequencyVelocity M w
  let B := a⁻¹ • (e t).toContinuousLinearMap
  let W : Velocity := fun z => spatialTranspose B (w (B z.1 + center t))
  ∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource a (e t) (fderiv ℝ U (center t))
    (spatialAffineRemainder U (center t) (B y)) W (y, 0))

set_option maxHeartbeats 950000 in
/-- The exact affine source pairing is continuous on a regular window,
    with no time regularity assumptions on the scalar trace. -/
theorem SolvesOn.continuousOn_parabolicAffineLowSourceTrace {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s))
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    ContinuousOn (parabolicAffineLowSourceTrace scale origin M u center e Ψ) (Icc r s) := by
  let I := Icc r s
  let J := I ×ˢ (univ : Set Space)
  let a : ℝ := scale
  let clock := physicalTime scale origin
  let w (t : ℝ) (x : Space) := u (x, clock t)
  let U (t : ℝ) := periodicLowFrequencyVelocity M (w t)
  let B (t : ℝ) : EndSpace := a⁻¹ • (e t).toContinuousLinearMap
  let Φ (t : ℝ) := parabolicAffineLowReceiver a (e t) (U t) (center t) Ψ
  let Y (z : ℝ × Space) : Spacetime := (B z.1 z.2 + center z.1, clock z.1)
  let f (t : ℝ) (y : Space) := dotVelocity (Φ t y) (u (Y (t, y)))
  have hΦ : ContinuousOn (fun z : ℝ × Space => Φ z.1 z.2) J :=
    hu.continuousOn_parabolicAffineLowReceiver_uncurry hν hM hrs scale center e hclock hc he hΨ
  have hclockc : ContinuousOn clock I := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  have hB : ContinuousOn (fun z : ℝ × Space => B z.1 z.2) J :=
    (continuousOn_first (he.const_smul a⁻¹)).clm_apply continuous_snd.continuousOn
  have hY : ContinuousOn Y J := (hB.add (continuousOn_first hc)).prodMk (continuousOn_first hclockc)
  have hYmap : MapsTo Y J (before T) := fun z hz => (mem_before _ _).mpr (hclock hz.1)
  have hV : ContinuousOn (fun z : ℝ × Space => u (Y z)) J := hu.velocitySmooth.continuousOn.comp hY hYmap
  have hf : ContinuousOn f.uncurry J := by
    change ContinuousOn (fun z : ℝ × Space => ∑ i : Fin 3, Φ z.1 z.2 i * u (Y z) i) J
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hΦ).mul ((continuous_apply i).comp_continuousOn hV)
  have hfs (t : ℝ) (y : Space) (_ : t ∈ I) (hy : y ∉ tsupport Ψ) : f t y = 0 := by
    have hzero : parabolicAffineLowAdjoint a (e t) (U t) (center t) Ψ y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (tsupport_parabolicAffineLowAdjoint_subset a (e t) (U t) (center t) Ψ h))
    simp [f, Φ, parabolicAffineLowReceiver, hzero, dotVelocity]
  have hInt : ContinuousOn (fun t => ∫ y, f t y) I := continuousOn_integral_of_compact_support hΨc hf hfs
  apply hInt.congr
  intro t ht
  have ht' := hclock ht
  have hU : ContDiff ℝ 1 (U t) := by
    apply contDiff_pi.mpr
    intro i
    exact Complex.reCLM.contDiff.comp ((smooth_scalarPolynomial (annularCutoffModes M)
      (fun n => velocityFourierCoeff (w t) n i)).of_le (by simp))
  exact integral_parabolicAffineLowSource_eq_receiver scale (e t)
    (hu.smoothPeriodicSolenoidal_slice ht') hU (hu.periodicLowFrequencyVelocity_divergence_zero ht')
    hΨ hΨc (center t)

private theorem continuousOn_affineFourierTestCoefficient {I : Set ℝ}
    {B : ℝ → EndSpace} {x : ℝ → Space} {Φ : ℝ → Space → Space} {K : Set Space}
    (hB : ContinuousOn B I) (hx : ContinuousOn x I) (hK : IsCompact K)
    (hΦ : ContinuousOn (fun z : ℝ × Space => Φ z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hz : ∀ t ∈ I, ∀ y ∉ K, Φ t y = 0) (k : WaveVector) (i : Fin 3) :
    ContinuousOn (fun t => affineFourierTestCoefficient (B t) (x t) (Φ t) k i) I := by
  let f (t : ℝ) (y : Space) : ℂ := (Φ t y i : ℂ) * modeCharacter k (B t y + x t)
  have hf : ContinuousOn f.uncurry (I ×ˢ (univ : Set Space)) := by
    have hpos : ContinuousOn (fun z : ℝ × Space => B z.1 z.2 + x z.1) (I ×ˢ (univ : Set Space)) :=
      ((continuousOn_first hB).clm_apply continuous_snd.continuousOn).add (continuousOn_first hx)
    exact ((Complex.continuous_ofReal.comp (continuous_apply i)).comp_continuousOn hΦ).mul
      ((smooth_modeCharacter k).continuous.comp_continuousOn hpos)
  exact continuousOn_integral_of_compact_support hK hf (fun t y ht hy => by simp [hz t ht y hy])

/-- The part of an affine source trace captured by a fixed Fourier list. -/
noncomputable def parabolicAffineLowFourierTrace (S : Finset WaveVector) (scale : ℝˣ) (origin M : ℝ)
    (u : Velocity) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : Space → Space) (t : ℝ) : ℝ :=
  let a : ℝ := scale
  let w (x : Space) := u (x, physicalTime scale origin t)
  let U := periodicLowFrequencyVelocity M w
  let B := a⁻¹ • (e t).toContinuousLinearMap
  let Φ := parabolicAffineLowReceiver a (e t) U (center t) Ψ
  ∑ i : Fin 3, (∑ k ∈ S, velocityFourierCoeff w k i * affineFourierTestCoefficient B (center t) Φ k i).re

set_option maxHeartbeats 750000 in
/-- The finite Fourier approximation of the affine work is itself a
    continuous test along the actual chart. -/
theorem SolvesOn.continuousOn_parabolicAffineLowFourierTrace {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (S : Finset WaveVector) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s))
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    ContinuousOn (parabolicAffineLowFourierTrace S scale origin M u center e Ψ) (Icc r s) := by
  let I := Icc r s
  let a : ℝ := scale
  let clock := physicalTime scale origin
  let w (t : ℝ) (x : Space) := u (x, clock t)
  let U (t : ℝ) := periodicLowFrequencyVelocity M (w t)
  let B (t : ℝ) : EndSpace := a⁻¹ • (e t).toContinuousLinearMap
  let Φ (t : ℝ) := parabolicAffineLowReceiver a (e t) (U t) (center t) Ψ
  have ht : clock s ∈ Ico 0 T := hclock ⟨hrs, le_rfl⟩
  have htime : MapsTo clock I (Icc 0 (clock s)) := fun t ht =>
    ⟨(hclock ht).1, add_le_add (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) le_rfl⟩
  have hclk : ContinuousOn clock I := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  have hΦ : ContinuousOn (fun z : ℝ × Space => Φ z.1 z.2) (I ×ˢ (univ : Set Space)) :=
    hu.continuousOn_parabolicAffineLowReceiver_uncurry hν hM hrs scale center e hclock hc he hΨ
  have hz (t : ℝ) (_ : t ∈ I) (y : Space) (hy : y ∉ tsupport Ψ) : Φ t y = 0 := by
    have hzero : parabolicAffineLowAdjoint a (e t) (U t) (center t) Ψ y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (tsupport_parabolicAffineLowAdjoint_subset a (e t) (U t) (center t) Ψ h))
    simp [Φ, parabolicAffineLowReceiver, hzero]
  change ContinuousOn (fun t => ∑ i : Fin 3,
    (∑ k ∈ S, velocityFourierCoeff (w t) k i * affineFourierTestCoefficient (B t) (center t) (Φ t) k i).re) I
  apply continuousOn_finset_sum
  intro i _
  apply Complex.continuous_re.comp_continuousOn
  apply continuousOn_finset_sum
  intro k _
  have hvel := (hu.continuousOn_velocityFourierCoeff ht.2 k).comp hclk htime
  exact ((continuous_apply i).comp_continuousOn hvel).mul
    (continuousOn_affineFourierTestCoefficient (he.const_smul a⁻¹) hc hΨc hΦ hz k i)

set_option maxHeartbeats 900000 in
/-- The Fourier list and root threshold can be fixed before the chart
    so that every running affine source integral on the window is
    approximated within the prescribed stage error. -/
theorem SolvesOn.exists_recurrent_affineLow_running_cutoff {T ν t₀ b r s θ R E L ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht₀ : t₀ ∈ Ico 0 T) (hb : b < T) (hrs : r ≤ s)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∃ S : Finset WaveVector, ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ ε ∧
      ∀ origin : ℝ, MapsTo (physicalTime scale origin) (Icc r s) (Icc 0 b) →
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) (a⁻¹ ^ 2) center e (Icc r s) →
        (∀ t ∈ Icc r s, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ Ψ : Space → Space, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
        (∀ t ∈ Icc r s, ∀ y ∈ tsupport Ψ, ‖e t y‖ ≤ R) →
        (∫ y, (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)) ≤ L →
      ∀ q ∈ Icc r s,
        |(∫ t in r..q, parabolicAffineLowSourceTrace scale origin M u center e Ψ t) -
          (∫ t in r..q, parabolicAffineLowFourierTrace S scale origin M u center e Ψ t)| ≤ ε := by
  let η := ε / (1 + (s - r))
  have hlen : 0 ≤ s - r := sub_nonneg.mpr hrs
  have hden : 0 < 1 + (s - r) := by positivity
  have hη : 0 < η := div_pos hε hden
  have hηε : η ≤ ε := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg hε.le hlen]
  obtain ⟨Λ, hΛ, S, hcut⟩ := hu.exists_recurrent_affineLow_fourier_cutoff (R := R) hν ht₀ hb
    hθ₁ hθ₂ hE hL hη
  refine ⟨Λ, hΛ, S, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, htest⟩ := hcut scale hscale
  refine ⟨hreset.trans hηε, ?_⟩
  intro origin hclock center e hchart hE' Ψ hΨ hΨc hcore hL' q hq
  have hM : 1 ≤ M := Real.one_le_rpow (hΛ.trans hscale) (by linarith)
  have hclock' : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T) := fun t ht =>
    ⟨(hclock ht).1, (hclock ht).2.trans_lt hb⟩
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  let f := parabolicAffineLowSourceTrace scale origin M u center e Ψ
  let g := parabolicAffineLowFourierTrace S scale origin M u center e Ψ
  have hf : ContinuousOn f (Icc r s) :=
    hu.continuousOn_parabolicAffineLowSourceTrace hν hM hrs scale center e hclock' hc he hΨ hΨc
  have hg : ContinuousOn g (Icc r s) :=
    hu.continuousOn_parabolicAffineLowFourierTrace hν hM hrs S scale center e hclock' hc he hΨ hΨc
  have hIq : Icc r q ⊆ Icc r s := Icc_subset_Icc_right hq.2
  have hfi : IntervalIntegrable f volume r q := (hf.mono hIq).intervalIntegrable_of_Icc hq.1
  have hgi : IntervalIntegrable g volume r q := (hg.mono hIq).intervalIntegrable_of_Icc hq.1
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : ‖f t - g t‖ ≤ η := by
    rw [Real.norm_eq_abs]
    exact htest (physicalTime scale origin t) (hclock (hIq ht)) (e t) (hE' t (hIq ht)).1 (hE' t (hIq ht)).2
      (center t) Ψ hΨ hΨc (hcore t (hIq ht)) hL'
  change |(∫ t in r..q, f t) - (∫ t in r..q, g t)| ≤ ε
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

/-- A recorded upper hit is the first hit after a lower reset. -/
def LowerResetUpperHit (f : ℝ → ℝ) (r s lower upper t : ℝ) : Prop :=
  t ∈ Icc r s ∧ f t = upper ∧
    ∃ a ∈ Ico r t, f a ≤ lower ∧ ∀ q ∈ Ico a t, f q < upper

/-- A finite stage of continuous scalar tests has a finite set of all
    first upper hits allowed by its lower reset rule. -/
theorem finite_lowerResetUpperHit_records {ι : Type*} (labels : Finset ι)
    {r s : ℝ} (f : ι → ℝ → ℝ) (lower upper : ι → ℝ)
    (hcont : ∀ i ∈ labels, ContinuousOn (f i) (Icc r s)) (hgap : ∀ i ∈ labels, lower i < upper i) :
    {z : ι × ℝ | z.1 ∈ labels ∧ LowerResetUpperHit (f z.1) r s (lower z.1) (upper z.1) z.2}.Finite := by
  let events := {z : ι × ℝ | z.1 ∈ labels ∧ LowerResetUpperHit (f z.1) r s (lower z.1) (upper z.1) z.2}
  let tag (z : events) : labels := ⟨z.1.1, z.2.1⟩
  let time (z : events) := z.1.2
  have hseparate (v w : events) (hl : v.val.1 = w.val.1) (ht : time v < time w) :
      ∃ a ∈ Icc (time v) (time w), f v.val.1 a ≤ lower v.val.1 := by
    obtain ⟨a, ha, hlo, hearly⟩ := w.2.2.2.2
    have hva : time v < a := by
      by_contra! hn
      have h := hearly (time v) ⟨hn, ht⟩
      have hv : f v.val.1 (time v) = upper v.val.1 := v.2.2.2.1
      rw [← hl, hv] at h
      exact (lt_irrefl _ h)
    exact ⟨a, ⟨hva.le, ha.2.le⟩, by rwa [hl]⟩
  have hf : (univ : Set events).Finite := by
    apply finite_of_continuous_hysteresis_hits (time := time) (label := tag)
      (amplitude := fun i : labels => f i) (lower := fun i => lower i) (upper := fun i => upper i)
    · exact fun i => hcont i i.2
    · exact fun z => z.2.2.1
    · exact fun i => hgap i i.2
    · exact fun z => z.2.2.2.1.ge
    · intro v w hne hl
      have h : v.val.1 = w.val.1 := congrArg Subtype.val hl
      have ht : time v ≠ time w := fun e => hne (Subtype.ext (Prod.ext h e))
      rcases lt_or_gt_of_ne ht with ht | ht
      · obtain ⟨a, ha, hlow⟩ := hseparate v w h ht
        exact ⟨a, by simpa only [min_eq_left ht.le, max_eq_right ht.le] using ha, hlow⟩
      · obtain ⟨a, ha, hlow⟩ := hseparate w v h.symm ht
        have hh : f v.val.1 a ≤ lower v.val.1 := by rwa [h]
        exact ⟨a, by simpa only [min_eq_right ht.le, max_eq_left ht.le] using ha, hh⟩
  exact finite_coe_iff.mp (Set.finite_univ_iff.mp hf)

set_option maxHeartbeats 770000 in
/-- The compact affine sources have a finite registry of exact running
    charge crossings. A strict charge after a lower reset selects an
    earlier record for the same test. -/
theorem SolvesOn.exists_affineLowSource_crossing_records {ι : Type*} {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc r s))
    (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i))
    (lower upper : ι → ℝ) (hgap : ∀ i ∈ labels, lower i < upper i) :
    let work (i : ι) (q : ℝ) := |∫ t in r..q, parabolicAffineLowSourceTrace scale origin M u center e (Ψ i) t|
    ∃ records : Finset (ι × ℝ),
      (∀ i q, (i, q) ∈ records ↔ i ∈ labels ∧ LowerResetUpperHit (work i) r s (lower i) (upper i) q) ∧
      ∀ i ∈ labels, ∀ a t : ℝ, a ∈ Icc r t → t ≤ s →
        work i a ≤ lower i → upper i < work i t → ∃ q ∈ Ioo a t, (i, q) ∈ records := by
  classical
  intro work
  have hcenter : ContinuousOn center (Icc r s) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  have hcont (i : ι) (hi : i ∈ labels) : ContinuousOn (work i) (Icc r s) := by
    have h := hu.continuousOn_parabolicAffineLowSourceTrace hν hM hrs scale center e hclock hcenter he
      (hΨ i hi) (hΨc i hi)
    have hint := h.intervalIntegrable_of_Icc (μ := volume) hrs
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : r ∈ uIcc r s)
    simpa only [work, uIcc_of_le hrs] using hprim.abs
  let F := finite_lowerResetUpperHit_records labels work lower upper hcont hgap
  refine ⟨F.toFinset, fun i q => F.mem_toFinset, ?_⟩
  intro i hi a t ha ht hlo hhi
  have hsub : Icc a t ⊆ Icc r s := Icc_subset_Icc ha.1 ht
  obtain ⟨q, hq, hval, hearly⟩ := exists_first_crossing ha.2 ((hcont i hi).mono hsub)
    (hlo.trans_lt (hgap i hi)) hhi.le
  have hqt : q < t := lt_of_le_of_ne hq.2 (fun h => hhi.ne (h ▸ hval.symm))
  refine ⟨q, ⟨hq.1, hqt⟩, F.mem_toFinset.mpr ?_⟩
  exact ⟨hi, ⟨ha.1.trans hq.1.le, hq.2.trans ht⟩, hval, a, ⟨ha.1, hq.1⟩, hlo, hearly⟩

/-- A uniform trace error shifts the two frontiers inward. A retained
    upper hit still certifies a lower bound for the underlying charge. -/
theorem exists_retained_crossing_records {ι : Type*}
    {r s δ : ℝ} (labels : Finset ι) (f g : ι → ℝ → ℝ) (lower upper : ι → ℝ)
    (hcont : ∀ i ∈ labels, ContinuousOn (g i) (Icc r s))
    (hgap : ∀ i ∈ labels, lower i + δ < upper i - δ)
    (herr : ∀ i ∈ labels, ∀ t ∈ Icc r s, |g i t - f i t| ≤ δ) :
    ∃ records : Finset (ι × ℝ),
      (∀ i q, (i, q) ∈ records ↔ i ∈ labels ∧ LowerResetUpperHit (g i) r s (lower i + δ) (upper i - δ) q) ∧
      ∀ i ∈ labels, ∀ a t : ℝ, a ∈ Icc r t → t ≤ s →
        f i a ≤ lower i → upper i < f i t →
        ∃ q ∈ Ioo a t, (i, q) ∈ records ∧ upper i - 2 * δ ≤ f i q := by
  classical
  let F := finite_lowerResetUpperHit_records labels g (fun i => lower i + δ) (fun i => upper i - δ) hcont hgap
  refine ⟨F.toFinset, fun i q => F.mem_toFinset, ?_⟩
  intro i hi a t ha ht hlo hhi
  have ha' : a ∈ Icc r s := ⟨ha.1, ha.2.trans ht⟩
  have ht' : t ∈ Icc r s := ⟨ha.1.trans ha.2, ht⟩
  have hreset : g i a ≤ lower i + δ := by linarith only [hlo, (abs_le.mp (herr i hi a ha')).2]
  have htest : upper i - δ < g i t := by linarith only [hhi, (abs_le.mp (herr i hi t ht')).1]
  obtain ⟨q, hq, hval, hearly⟩ := exists_first_crossing ha.2 ((hcont i hi).mono (Icc_subset_Icc ha.1 ht))
    (hreset.trans_lt (hgap i hi)) htest.le
  have hqt : q < t := lt_of_le_of_ne hq.2 (fun h => htest.ne (h ▸ hval.symm))
  have hqs : q ∈ Icc r s := ⟨ha.1.trans hq.1.le, hqt.le.trans ht⟩
  refine ⟨q, ⟨hq.1, hqt⟩, F.mem_toFinset.mpr ⟨hi, hqs, hval, a, ⟨ha.1, hq.1⟩, hreset, hearly⟩, ?_⟩
  linarith only [hval, (abs_le.mp (herr i hi q hqs)).2]

set_option maxHeartbeats 850000 in
/-- A strict affine source charge after a lower reset selects an earlier
    record from the fixed Fourier list, with a certified true charge. -/
theorem SolvesOn.exists_affineLowFourier_crossing_records {ι : Type*} {T ν origin M r s δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (S : Finset WaveVector) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc r s))
    (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i))
    (lower upper : ι → ℝ) (hgap : ∀ i ∈ labels, lower i + δ < upper i - δ)
    (herror : ∀ i ∈ labels, ∀ q ∈ Icc r s,
      |(∫ t in r..q, parabolicAffineLowSourceTrace scale origin M u center e (Ψ i) t) -
        (∫ t in r..q, parabolicAffineLowFourierTrace S scale origin M u center e (Ψ i) t)| ≤ δ) :
    let f (i : ι) (q : ℝ) := |∫ t in r..q, parabolicAffineLowSourceTrace scale origin M u center e (Ψ i) t|
    let g (i : ι) (q : ℝ) := |∫ t in r..q, parabolicAffineLowFourierTrace S scale origin M u center e (Ψ i) t|
    ∃ records : Finset (ι × ℝ),
      (∀ i q, (i, q) ∈ records ↔ i ∈ labels ∧ LowerResetUpperHit (g i) r s (lower i + δ) (upper i - δ) q) ∧
      ∀ i ∈ labels, ∀ a t : ℝ, a ∈ Icc r t → t ≤ s →
        f i a ≤ lower i → upper i < f i t →
        ∃ q ∈ Ioo a t, (i, q) ∈ records ∧ upper i - 2 * δ ≤ f i q := by
  intro f g
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  have hcont (i : ι) (hi : i ∈ labels) : ContinuousOn (g i) (Icc r s) := by
    have h := hu.continuousOn_parabolicAffineLowFourierTrace hν hM hrs S scale center e hclock hc he
      (hΨ i hi) (hΨc i hi)
    have hint := h.intervalIntegrable_of_Icc (μ := volume) hrs
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : r ∈ uIcc r s)
    simpa only [g, uIcc_of_le hrs] using hprim.abs
  refine exists_retained_crossing_records labels f g lower upper hcont hgap ?_
  intro i hi q hq
  rw [abs_sub_comm]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (herror i hi q hq)

end NavierStokes
