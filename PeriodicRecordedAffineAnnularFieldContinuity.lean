import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicRecordedAffineAnnularCutoffState
import AffinePeriodicFrameRegularity

open Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- The finite physical mode sections preserve continuity of the forward
    velocity, pressure, and velocity directional derivative in the moving chart. -/
theorem SolvesOn.continuousOn_periodicTerminalAnnular_fields
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b)) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let J := Icc a b ×ˢ (univ : Set V)
    ContinuousOn (fun q : ℝ × V => W (chart q.2, q.1)) J ∧
      ContinuousOn (fun q : ℝ × V => P (chart q.2, q.1)) J ∧
      ∀ d : ℝ × V → Space, ContinuousOn d J →
        ContinuousOn (fun q : ℝ × V => spatialFDeriv W (chart q.2, q.1) (d q)) J := by
  intro clock B W P J
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let X (q : ℝ × V) := B q.1 (chart q.2) + center q.1
  let A (q : ℝ × V) := spatialTranspose (B q.1).toContinuousLinearMap
  let s := clock b
  have hs : s < T := (hclock ⟨hab, le_rfl⟩).2
  have hcenter : ContinuousOn center (Icc a b) := fun t ht => (hchart t ht).1.continuousWithinAt
  obtain ⟨_, hF, _, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  have hFst : MapsTo (Prod.fst : ℝ × V → ℝ) J (Icc a b) := fun _ hx => hx.1
  have hB : ContinuousOn (fun q : ℝ × V => (B q.1).toContinuousLinearMap) J := by
    have h := (hF.const_smul ((scale : ℝ)⁻¹)).comp continuous_fst.continuousOn hFst
    simpa only [B, parabolicFrame_toCLM] using h
  have hA : ContinuousOn A J := spatialTranspose.continuous.comp_continuousOn hB
  have hX : ContinuousOn X J :=
    (hB.clm_apply ((chart.continuous.comp continuous_snd).continuousOn)).add
      (hcenter.comp continuous_fst.continuousOn hFst)
  have hmap : MapsTo (fun q : ℝ × V => clock q.1) J (Icc 0 s) := fun _ hq =>
    ⟨(hclock hq.1).1, physicalTime_monotone scale origin hq.1.2⟩
  have htime : Continuous (fun q : ℝ × V => clock q.1) :=
    (continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt).comp continuous_fst
  have hcoeff (k : WaveVector) : ContinuousOn (fun t => c t k) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs k
  have hc (k : WaveVector) : ContinuousOn (fun q : ℝ × V => c (clock q.1) k) J :=
    (hcoeff k).comp htime.continuousOn hmap
  have hp (k : WaveVector) : ContinuousOn (fun q : ℝ × V => fourierPressure (c (clock q.1)) k) J :=
    (continuousOn_fourierPressure
      (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs)
      hcoeff k).comp htime.continuousOn hmap
  let Vread (q : ℝ × V) := periodicTerminalSectionRead O (c (clock q.1)) (X q)
  have hRead (m : ℝ × V → WaveVector → ComplexVelocity)
      (hm : ∀ k ∈ O, ContinuousOn (fun q => m q k) J) :
      ContinuousOn (fun q => periodicTerminalSectionRead O (m q) (X q)) J :=
    continuousOn_periodicTerminalSectionRead_comp O m X hm hX
  have hVread : ContinuousOn Vread J := hRead (fun q => c (clock q.1)) (fun k _ => hc k)
  have hW : ContinuousOn (fun q : ℝ × V => W (chart q.2, q.1)) J :=
    hA.clm_apply hVread
  have hPpoly : ContinuousOn
      (fun q : ℝ × V => ∑ k ∈ O, fourierPressure (c (clock q.1)) k * modeCharacter k (X q)) J :=
    continuousOn_finset_sum O fun k _ => (hp k).mul ((smooth_modeCharacter k).continuous.comp_continuousOn hX)
  have hP : ContinuousOn (fun q : ℝ × V => P (chart q.2, q.1)) J := by
    change ContinuousOn (fun q : ℝ × V => (∑ k ∈ O, fourierPressure (c (clock q.1)) k * modeCharacter k (X q)).re) J
    exact Complex.continuous_re.comp_continuousOn hPpoly
  refine ⟨hW, hP, ?_⟩
  · intro d hd
    let D (q : ℝ × V) := B q.1 (d q)
    have hD : ContinuousOn D J := hB.clm_apply hd
    have hread := hRead (fun q k => modePhase k (D q) • c (clock q.1) k)
      (fun k _ => ((modePhase k).continuous.comp_continuousOn hD).smul (hc k))
    let R (q : ℝ × V) := A q (periodicTerminalSectionRead O
      (fun k => modePhase k (D q) • c (clock q.1) k) (X q))
    have hR : ContinuousOn R J := hA.clm_apply hread
    apply hR.congr
    intro q _
    let v := periodicTerminalAnnularVelocity O (fun x => u (x, clock q.1))
    let f := spatialTranspose (B q.1).toContinuousLinearMap
    have hv : ContDiff ℝ ∞ v := smooth_periodicTerminalAnnularVelocity O _
    have hpos := (B q.1).toContinuousLinearMap.hasFDerivAt (x := chart q.2) |>.add_const (center q.1)
    have hf := f.hasFDerivAt.comp (chart q.2) (((hv.differentiable (by simp) (X q)).hasFDerivAt).comp (chart q.2) hpos)
    have hderiv : spatialFDeriv W (chart q.2, q.1) (d q) = f (fderiv ℝ v (X q) (D q)) :=
      congrArg (fun L : Space →L[ℝ] Space => L (d q)) hf.fderiv
    change spatialFDeriv W (chart q.2, q.1) (d q) = R q
    exact hderiv.trans (congrArg f (fderiv_periodicTerminalSectionRead_apply O (c (clock q.1)) (X q) (D q)))

#print axioms SolvesOn.continuousOn_periodicTerminalAnnular_fields

end NavierStokes
