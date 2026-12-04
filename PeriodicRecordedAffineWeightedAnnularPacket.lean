import PeriodicRecordedAffineWeightedAnnularMomentum
import PeriodicAffineAnnularMovingSymbol
import PeriodicRecordedAffineAnnularCutoffState
import AffinePeriodicFrameRegularity
import PeriodicLowFrequencyCenterContinuity
import CompactSupportL2PacketMomentum

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- The sampled annular symbol in the periodic chart produces a compactly
    supported spatial L² path. Its derivative includes the exact moving
    symbol rate in addition to the original weighted momentum. -/
theorem SolvesOn.exists_periodicSampledAnnular_cutoff_packet_momentum
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (O : Finset WaveVector) (m : V → ℝ) (hm : ContDiff ℝ 1 m)
    (χ : V → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    let clock := physicalTime scale origin
    let σ := (scale : ℝ)⁻¹ ^ 2
    let low (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let F' (t : ℝ) := σ • (fderiv ℝ (low t) (center t)).comp (F t).toContinuousLinearMap
    let center' (t : ℝ) := σ • low t (center t)
    let B := parabolicFrame (fun _ => scale) F
    let B' (t : ℝ) := (scale : ℝ)⁻¹ • F' t
    let g (t : ℝ) := periodicAffineAnnularSymbolSample scale (F t) m
    let dg (t : ℝ) := periodicAffineAnnularSymbolSampleRate scale (F t) (F' t) m
    let χS (x : Space) := χ (chart.symm x)
    let field (q : ℝ × V) := periodicTerminalWeightedAnnularCutoffField O g clock B center χS u (chart q.2, q.1)
    let source (q : ℝ × V) :=
      periodicTerminalWeightedAnnularCutoffMomentum ν σ O g dg clock B center center' B' χS u (chart q.2, q.1)
    let J := Icc a b
    ∃ U G : ℝ → Packet, ContinuousOn G J ∧
      (∀ t ∈ J, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (field (t, y))) ∧
      (∀ t ∈ J, ∀ᵐ y ∂vol, G t y = complexAffineVelocity (source (t, y))) ∧
      ∀ t ∈ J, HasDerivAt U (G t) t := by
  intro clock σ low F' center' B B' g dg χS field source J
  obtain ⟨hFderiv, hF, _, hF', _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν.le hM hab scale center F hclock hchart
  have hCenter : ContinuousOn center J := fun t ht => (hchart t ht).1.continuousWithinAt
  have hCenter' : ContinuousOn center' J :=
    (hu.continuousOn_periodicLowFrequencyVelocityAlongCenter hν.le hM hab scale center hclock hCenter).const_smul σ
  have hB (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun t => (B t).toContinuousLinearMap) (B' t) J t := by
    simpa only [B, parabolicFrame_toCLM] using (hFderiv t ht).const_smul ((scale : ℝ)⁻¹)
  have hBc : ContinuousOn (fun t => (B t).toContinuousLinearMap) J := fun t ht => (hB t ht).continuousWithinAt
  have hB'c : ContinuousOn B' J := hF'.const_smul ((scale : ℝ)⁻¹)
  have hGate (k : WaveVector) := periodicAffineAnnularSymbolSample_regularity (scale : ℝ) F F' hFderiv hF' m hm k
  have hg (k : WaveVector) : ContinuousOn (fun t => g t k) J :=
    fun t ht => ((hGate k).1 t ht).continuousWithinAt
  have hdg (k : WaveVector) : ContinuousOn (fun t => dg t k) J := (hGate k).2
  let s := clock b
  have hs : s < T := (hclock ⟨hab, le_rfl⟩).2
  have hMap : MapsTo clock J (Icc 0 s) := fun _ ht => ⟨(hclock ht).1, physicalTime_monotone scale origin ht.2⟩
  have hClock : Continuous clock :=
    continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  let c₀ (r : ℝ) := velocityFourierCoeff (fun x => u (x, r))
  let c (t : ℝ) := c₀ (clock t)
  let f (t : ℝ) := fourierRhs ν (c t)
  have hc₀ (k : WaveVector) : ContinuousOn (fun r => c₀ r k) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs k
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) J :=
    (hc₀ k).comp hClock.continuousOn hMap
  have hf (k : WaveVector) : ContinuousOn (fun t => f t k) J :=
    (continuousOn_fourierRhs (uniformFourierDecayOn_of_smooth_periodic_prefix
      hu.velocitySmooth hu.velocityPeriodic hs) hc₀ ν k).comp hClock.continuousOn hMap
  let A := J ×ˢ (univ : Set V)
  let X (q : ℝ × V) := B q.1 (chart q.2) + center q.1
  let X' (q : ℝ × V) := B' q.1 (chart q.2) + center' q.1
  have hTime : MapsTo (Prod.fst : ℝ × V → ℝ) A J := fun _ hq => hq.1
  have hX : ContinuousOn X A :=
    ((hBc.comp continuous_fst.continuousOn hTime).clm_apply
      (chart.continuous.comp continuous_snd).continuousOn).add
        (hCenter.comp continuous_fst.continuousOn hTime)
  have hX' : ContinuousOn X' A :=
    ((hB'c.comp continuous_fst.continuousOn hTime).clm_apply
      (chart.continuous.comp continuous_snd).continuousOn).add
        (hCenter'.comp continuous_fst.continuousOn hTime)
  have hRead (d : ℝ × V → WaveVector → ComplexVelocity)
      (hd : ∀ k ∈ O, ContinuousOn (fun q => d q k) A) :
      ContinuousOn (fun q => periodicTerminalSectionRead O (d q) (X q)) A :=
    continuousOn_periodicTerminalSectionRead_comp O d X hd hX
  have hWeighted (w : ℝ → WaveVector → ℝ) (v : ℝ → WaveVector → ComplexVelocity)
      (hw : ∀ k, ContinuousOn (fun t => w t k) J) (hv : ∀ k, ContinuousOn (fun t => v t k) J) :
      ContinuousOn (fun q => periodicTerminalWeightedSectionRead O (w q.1) (v q.1) (X q)) A := by
    apply hRead
    intro k _
    exact ((Complex.continuous_ofReal.comp_continuousOn (hw k)).smul (hv k)).comp
      continuous_fst.continuousOn hTime
  have hV := hWeighted g c hg hc
  have hForce := hWeighted g f hg hf
  have hRate := hWeighted dg c hdg hc
  have hAdvection : ContinuousOn (fun q => fderiv ℝ
      (periodicTerminalWeightedSectionRead O (g q.1) (c q.1)) (X q) (X' q)) A := by
    simp only [periodicTerminalWeightedSectionRead, fderiv_periodicTerminalSectionRead_apply]
    apply hRead
    intro k _
    exact ((modePhase k).continuous.comp_continuousOn hX').smul
      (((Complex.continuous_ofReal.comp_continuousOn (hg k)).smul (hc k)).comp
        continuous_fst.continuousOn hTime)
  have hTr := spatialTranspose.continuous.comp_continuousOn (hBc.comp continuous_fst.continuousOn hTime)
  have hTr' := spatialTranspose.continuous.comp_continuousOn (hB'c.comp continuous_fst.continuousOn hTime)
  have hχc₀ : ContinuousOn (fun q : ℝ × V => χ q.2) A := (hχ.comp continuous_snd).continuousOn
  have hField : ContinuousOn field A := by
    simpa only [field, periodicTerminalWeightedAnnularCutoffField, χS, chart.symm_apply_apply]
      using hχc₀.smul (hTr.clm_apply hV)
  have hSource : ContinuousOn source A := by
    simpa only [source, periodicTerminalWeightedAnnularCutoffMomentum, χS, chart.symm_apply_apply]
      using hχc₀.smul ((hTr'.clm_apply hV).add (hTr.clm_apply
        (((hForce.const_smul σ).add hRate).add hAdvection)))
  have hZero (y : V) (hy : y ∉ tsupport χ) : χS (chart y) = 0 := by
    simpa only [χS, chart.symm_apply_apply] using image_eq_zero_of_notMem_tsupport hy
  refine exists_packet_timeDerivative_of_compactSupported_realField hab χ hχc field source
    hField hSource ?_ ?_ ?_
  · intro _ _ y hy
    simp only [field, periodicTerminalWeightedAnnularCutoffField, hZero y hy, zero_smul]
  · intro _ _ y hy
    simp only [source, periodicTerminalWeightedAnnularCutoffMomentum, hZero y hy, zero_smul]
  · intro t ht y _
    exact hu.hasDerivWithinAt_periodicTerminalWeightedAnnular_cutoff hν hs O g dg ht
      (fun k _ => (hGate k).1 t ht) hMap (physicalTime_hasDerivAt scale origin t).hasDerivWithinAt
      B B' (hB t ht) center center' (hchart t ht).1 χS (chart y)

#print axioms SolvesOn.exists_periodicSampledAnnular_cutoff_packet_momentum

end NavierStokes
