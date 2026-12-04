import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicRecordedAffineAnnularCutoffState
import AffinePeriodicFrameRegularity
import PeriodicLowFrequencyCenterContinuity
import CompactSupportL2PacketMomentum

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- The exact annular equation gives continuous cutoff fields, with the
    physical Fourier section taken before the cutoff on both sides. -/
theorem SolvesOn.continuousOn_periodicTerminalAnnular_cutoff_momentum_fields
    {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a < b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) :
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center B (periodicTerminalAnnularForward O u)
    let Vcut (q : V × ℝ) := χS (chart q.1) • W (chart q.1, q.2)
    let clock := physicalTime scale origin
    let σ := (scale : ℝ)⁻¹ ^ 2
    let low (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let F' (t : ℝ) := σ • (fderiv ℝ (low t) (center t)).comp (F t).toContinuousLinearMap
    let center' (t : ℝ) := σ • low t (center t)
    let B' (t : ℝ) := (scale : ℝ)⁻¹ • F' t
    let R := periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' low χS u
    ContinuousOn Vcut (univ ×ˢ Icc a b) ∧
      ContinuousOn (fun q : V × ℝ => R (chart q.1, q.2)) (univ ×ˢ Icc a b) := by
  intro B χS W Vcut clock σ low F' center' B' R
  let J := Icc a b
  let Kχ := tsupport χ
  let s := clock b
  have hb : b ∈ J := ⟨hab.le, le_rfl⟩
  have hs : s < T := (hclock hb).2
  have hMap : MapsTo clock J (Icc 0 s) := fun t ht =>
    ⟨(hclock ht).1, physicalTime_monotone scale origin ht.2⟩
  obtain ⟨_, hF, _, hF', _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν.le hM hab.le scale center F hclock hchart
  have hcenter : ContinuousOn center J := fun t ht => (hchart t ht).1.continuousWithinAt
  have hB : ContinuousOn (fun t => (B t).toContinuousLinearMap) J := by
    simpa only [B, parabolicFrame_toCLM] using hF.const_smul ((scale : ℝ)⁻¹)
  have hB' : ContinuousOn B' J := hF'.const_smul ((scale : ℝ)⁻¹)
  have hClock : Continuous clock := continuous_iff_continuousAt.mpr fun t =>
    (physicalTime_hasDerivAt scale origin t).continuousAt
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hc₀ (k : WaveVector) : ContinuousOn (fun t => c t k) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs k
  have hcTime (k : WaveVector) : ContinuousOn (fun t => c (clock t) k) J :=
    (hc₀ k).comp hClock.continuousOn hMap
  have hcenter' : ContinuousOn center' J :=
    (hu.continuousOn_periodicLowFrequencyVelocityAlongCenter hν.le hM hab.le scale center hclock hcenter).const_smul σ
  let X (q : V × ℝ) := B q.2 (chart q.1) + center q.2
  let X' (q : V × ℝ) := B' q.2 (chart q.1) + center' q.2
  let Jv := (univ : Set V) ×ˢ J
  have hSnd : MapsTo (Prod.snd : V × ℝ → ℝ) Jv J := fun _ hq => hq.2
  have hX : ContinuousOn X Jv :=
    ((hB.comp continuous_snd.continuousOn hSnd).clm_apply
      (chart.continuous.comp continuous_fst).continuousOn).add (hcenter.comp continuous_snd.continuousOn hSnd)
  have hX' : ContinuousOn X' Jv :=
    ((hB'.comp continuous_snd.continuousOn hSnd).clm_apply
      (chart.continuous.comp continuous_fst).continuousOn).add (hcenter'.comp continuous_snd.continuousOn hSnd)
  have hRead (m : V × ℝ → WaveVector → ComplexVelocity)
      (hm : ∀ k ∈ O, ContinuousOn (fun q => m q k) Jv) :
      ContinuousOn (fun q => periodicTerminalSectionRead O (m q) (X q)) Jv :=
    continuousOn_periodicTerminalSectionRead_comp O m X hm hX
  have hVelocity := hRead (fun q => c (clock q.2)) (fun k _ => (hcTime k).comp continuous_snd.continuousOn hSnd)
  have hJet := hRead (fun q k => modePhase k (X' q) • c (clock q.2) k)
    (fun k _ => ((modePhase k).continuous.comp_continuousOn hX').smul
      ((hcTime k).comp continuous_snd.continuousOn hSnd))
  have hRhs := hRead (fun q => fourierRhs ν (c (clock q.2))) (fun k _ =>
    (continuousOn_fourierRhs (uniformFourierDecayOn_of_smooth_periodic_prefix
      hu.velocitySmooth hu.velocityPeriodic hs) hc₀ ν k).comp
        (hClock.comp continuous_snd).continuousOn (hMap.comp hSnd))
  have hBtr := spatialTranspose.continuous.comp_continuousOn (hB.comp continuous_snd.continuousOn hSnd)
  have hB'tr := spatialTranspose.continuous.comp_continuousOn (hB'.comp continuous_snd.continuousOn hSnd)
  have hχC : ContinuousOn (fun q : V × ℝ => χ q.1) Jv :=
    (hχ.comp continuous_fst).continuousOn
  have hVcont : ContinuousOn Vcut Jv := by
    have h := hχC.smul (hBtr.clm_apply hVelocity)
    simpa only [Vcut, χS, chart.symm_apply_apply] using h
  have hRchain (q : V × ℝ) : R (chart q.1, q.2) =
      χ q.1 • (spatialTranspose (B' q.2) (periodicTerminalSectionRead O (c (clock q.2)) (X q)) +
        spatialTranspose (B q.2).toContinuousLinearMap
          (σ • periodicTerminalSectionRead O (fourierRhs ν (c (clock q.2))) (X q) +
            periodicTerminalSectionRead O (fun k => modePhase k (X' q) • c (clock q.2) k) (X q))) := by
    let v := periodicTerminalAnnularVelocity O (fun x => u (x, clock q.2))
    let D := fderiv ℝ v (X q)
    let ℓ := low q.2 (X q)
    let A₁ := periodicTerminalSectionRead O (fourierRhs ν (c (clock q.2))) (X q)
    have hAdd := periodicTerminalSectionRead_fourierRhs_add_low_eq ν O (low q.2)
      (fun x => u (x, clock q.2)) (X q)
    have hFold : σ • (A₁ + D ℓ) + D (X' q - σ • ℓ) = σ • A₁ + D (X' q) := by
      rw [smul_add, map_sub, map_smul]
      abel
    have hJetEq : D (X' q) =
        periodicTerminalSectionRead O (fun k => modePhase k (X' q) • c (clock q.2) k) (X q) :=
      fderiv_periodicTerminalSectionRead_apply O (c (clock q.2)) (X q) (X' q)
    let P := spatialTranspose (B q.2).toContinuousLinearMap
    let r := spatialTranspose (B' q.2) (v (X q))
    let wrap (a : Space) := χ q.1 • (r + P a)
    have hForce :
        σ • (periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c (clock q.2) k) (X q) -
          spatialGradient (periodicTerminalAnnularPressure O (c (clock q.2))) (X q) -
          fderiv ℝ (fun x => u (x, clock q.2)) (X q) (u (X q, clock q.2) - ℓ) +
          periodicTerminalAnnularHighProjectionError O (low q.2) (fun x => u (x, clock q.2)) (X q) +
          periodicTerminalAnnularLowCommutator O (low q.2) (fun x => u (x, clock q.2)) (X q)) +
          D (X' q - σ • ℓ) = σ • A₁ + D (X' q) := by
      exact (congrArg (fun a : Space => σ • a + D (X' q - σ • ℓ)) hAdd.symm).trans hFold
    simpa only [R, periodicTerminalAnnularCutoffSplitSource, χS, chart.symm_apply_apply, hJetEq] using
      congrArg wrap hForce
  have hRcont : ContinuousOn (fun q : V × ℝ => R (chart q.1, q.2)) Jv := by
    simp only [hRchain]
    exact hχC.smul ((hB'tr.clm_apply hVelocity).add (hBtr.clm_apply ((hRhs.const_smul σ).add hJet)))
  exact ⟨hVcont, hRcont⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- The cutoff of the original annular Fourier section and its exact
    split source form a differentiable L² path on the closed chart strip. -/
theorem SolvesOn.exists_periodicTerminalAnnular_cutoff_packet_momentum
    {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a < b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center B (periodicTerminalAnnularForward O u)
    let Vcut (q : V × ℝ) := χS (chart q.1) • W (chart q.1, q.2)
    let clock := physicalTime scale origin
    let σ := (scale : ℝ)⁻¹ ^ 2
    let low (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let F' (t : ℝ) := σ • (fderiv ℝ (low t) (center t)).comp (F t).toContinuousLinearMap
    let center' (t : ℝ) := σ • low t (center t)
    let B' (t : ℝ) := (scale : ℝ)⁻¹ • F' t
    let R := periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' low χS u
    ∃ U G : ℝ → Packet, ContinuousOn G (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (y, t))) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, G t y = complexAffineVelocity (R (chart y, t))) ∧
      ∀ t ∈ Icc a b, HasDerivAt U (G t) t := by
  intro B χS W Vcut clock σ low F' center' B' R
  let J := Icc a b
  let field (q : ℝ × V) := Vcut (q.2, q.1)
  let source (q : ℝ × V) := R (chart q.2, q.1)
  obtain ⟨hV, hR⟩ :=
    hu.continuousOn_periodicTerminalAnnular_cutoff_momentum_fields hν hM hab scale O F center hclock hchart χ hχ
  have hField : ContinuousOn field (J ×ˢ univ) :=
    hV.comp continuous_swap.continuousOn (fun _ hq => ⟨mem_univ _, hq.1⟩)
  have hSource : ContinuousOn source (J ×ˢ univ) :=
    hR.comp continuous_swap.continuousOn (fun _ hq => ⟨mem_univ _, hq.1⟩)
  have hZero (y : V) (hy : y ∉ tsupport χ) : χS (chart y) = 0 := by
    simpa only [χS, chart.symm_apply_apply] using image_eq_zero_of_notMem_tsupport hy
  have hFieldZero (t : ℝ) (y : V) (hy : y ∉ tsupport χ) : field (t, y) = 0 := by
    simp only [field, Vcut, hZero y hy, zero_smul]
  have hSourceZero (t : ℝ) (y : V) (hy : y ∉ tsupport χ) : source (t, y) = 0 := by
    change χS (chart y) • _ = 0
    rw [hZero y hy, zero_smul]
  have hs : clock b < T := (hclock ⟨hab.le, le_rfl⟩).2
  have hMap : MapsTo clock J (Icc 0 (clock b)) := fun _ ht =>
    ⟨(hclock ht).1, physicalTime_monotone scale origin ht.2⟩
  obtain ⟨hFderiv, _, _, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν.le hM hab.le scale center F hclock hchart
  have hBderiv (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun t => (B t).toContinuousLinearMap) (B' t) J t := by
    simpa only [B, parabolicFrame_toCLM] using (hFderiv t ht).const_smul ((scale : ℝ)⁻¹)
  have hPoint (t : ℝ) (ht : t ∈ J) (y : V) :
      HasDerivWithinAt (fun q => field (q, y)) (source (t, y)) J t := by
    have h := hu.hasDerivWithinAt_periodicTerminalAnnular_cutoffOneForm_split hν hs O ht hMap
      (physicalTime_hasDerivAt scale origin t).hasDerivWithinAt (hchart t ht).1 B (hBderiv t ht)
      χS (low t) (chart y)
    change HasDerivWithinAt (fun q => field (q, y)) (source (t, y)) J t at h
    exact h
  exact exists_packet_timeDerivative_of_compactSupported_realField hab.le χ hc field source hField hSource
    (fun t _ y => hFieldZero t y) (fun t _ y => hSourceZero t y) (fun t ht y _ => hPoint t ht y)

#print axioms SolvesOn.continuousOn_periodicTerminalAnnular_cutoff_momentum_fields
#print axioms SolvesOn.exists_periodicTerminalAnnular_cutoff_packet_momentum

end NavierStokes
