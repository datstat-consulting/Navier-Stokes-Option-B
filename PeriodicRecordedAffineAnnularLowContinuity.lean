import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicRecordedAffineAnnularCutoffState
import CompactChartIntegrable
import AffineBesselDirection

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3300000 in
/-- The actual annular low projection commutator is jointly continuous
    and supported on the state cutoff. -/
theorem SolvesOn.continuousOn_terminalAnnularCutoffLowError
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (hCenter : ContinuousOn center (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) :
    let χS (x : Space) := χ (chart.symm x)
    let err (q : ℝ × V) := periodicTerminalAnnularCutoffLowError M scale origin O F center
      χS u (chart q.2, q.1)
    ContinuousOn err (Icc a b ×ˢ univ) ∧ ∀ t : ℝ, ∀ y ∉ tsupport χ, err (t, y) = 0 := by
  classical
  intro χS err
  let J := Icc a b
  let S := J ×ˢ (univ : Set V)
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let X (q : ℝ × V) := B q.1 (chart q.2) + center q.1
  let w (t : ℝ) (x : Space) := u (x, t)
  let c (t : ℝ) := velocityFourierCoeff (w t)
  let H := annularCutoffModes M
  let masked (t : ℝ) (k : WaveVector) := if k ∈ H then c t k else 0
  let s := clock b
  have hs : s < T := (hTime ⟨hab, le_rfl⟩).2
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs k
  have hm (k : WaveVector) : ContinuousOn (fun t => masked t k) (Icc 0 s) := by
    by_cases hk : k ∈ H
    · simpa only [masked, if_pos hk] using hc k
    · simpa only [masked, if_neg hk] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := Icc 0 s))
  have hconv (k : WaveVector) : ContinuousOn (fun t => fullConvection (masked t) (c t) k) (Icc 0 s) := by
    have hFinite (t : ℝ) : fullConvection (masked t) (c t) k =
        frequencyUnit • ∑ l ∈ H, convectionSummand k (masked t) (c t) l := by
      unfold fullConvection
      rw [tsum_eq_sum (s := H) (fun l hl => by simp [convectionSummand, masked, hl])]
    simp only [hFinite]
    exact (continuousOn_finset_sum H fun l _ => continuousOn_convectionSummand hm hc k l).const_smul _
  have hfst : MapsTo (Prod.fst : ℝ × V → ℝ) S J := fun _ hq => hq.1
  have hClockMap : MapsTo (fun q : ℝ × V => clock q.1) S (Icc 0 s) :=
    fun _ hq => ⟨(hTime hq.1).1, physicalTime_monotone scale origin hq.1.2⟩
  have hClock : Continuous (fun q : ℝ × V => clock q.1) :=
    (continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt).comp continuous_fst
  have hB : ContinuousOn (fun q : ℝ × V => (B q.1).toContinuousLinearMap) S := by
    simpa only [B, parabolicFrame_toCLM] using (hF.const_smul ((scale : ℝ)⁻¹)).comp continuous_fst.continuousOn hfst
  have hX : ContinuousOn X S :=
    (hB.clm_apply (chart.continuous.comp continuous_snd).continuousOn).add
      (hCenter.comp continuous_fst.continuousOn hfst)
  have hcTime (k : WaveVector) : ContinuousOn (fun q : ℝ × V => c (clock q.1) k) S :=
    (hc k).comp hClock.continuousOn hClockMap
  let low (q : ℝ × V) := periodicTerminalSectionRead H (c (clock q.1)) (X q)
  have hLow : ContinuousOn low S :=
    continuousOn_periodicTerminalSectionRead_comp H _ X (fun k _ => hcTime k) hX
  let jet (q : ℝ × V) := periodicTerminalSectionRead O (fun k => modePhase k (low q) • c (clock q.1) k) (X q)
  have hJet : ContinuousOn jet S := continuousOn_periodicTerminalSectionRead_comp O _ X
    (fun k _ => ((modePhase k).continuous.comp_continuousOn hLow).smul (hcTime k)) hX
  let conv (q : ℝ × V) := periodicTerminalSectionRead O (fullConvection (masked (clock q.1)) (c (clock q.1))) (X q)
  have hConv : ContinuousOn conv S := continuousOn_periodicTerminalSectionRead_comp O _ X
    (fun k _ => (hconv k).comp hClock.continuousOn hClockMap) hX
  have hErr : ContinuousOn err S := by
    have hTr := spatialTranspose.continuous.comp_continuousOn hB
    apply (((hχ.comp continuous_snd).continuousOn).smul
      (hTr.clm_apply ((hJet.sub hConv).const_smul ((scale : ℝ)⁻¹ ^ 2)))).congr
    intro q hq
    have hmask : velocityFourierCoeff (periodicLowFrequencyVelocity M (w (clock q.1))) = masked (clock q.1) :=
      funext (velocityFourierCoeff_periodicLowFrequencyVelocity (hu.smoothPeriodicSolenoidal_slice (hTime hq.1)) M)
    have hJetEq := fderiv_periodicTerminalSectionRead_apply O (c (clock q.1)) (X q) (low q)
    change fderiv ℝ (periodicTerminalAnnularVelocity O (w (clock q.1))) (X q)
      (periodicLowFrequencyVelocity M (w (clock q.1)) (X q)) = jet q at hJetEq
    change χ (chart.symm (chart q.2)) • spatialTranspose (B q.1).toContinuousLinearMap
      ((scale : ℝ)⁻¹ ^ 2 • periodicTerminalAnnularLowCommutator O
        (periodicLowFrequencyVelocity M (w (clock q.1))) (w (clock q.1)) (X q)) = _
    rw [chart.symm_apply_apply, periodicTerminalAnnularLowCommutator, hJetEq, hmask]
    rfl
  refine ⟨hErr, fun t y hy => ?_⟩
  have hZero : χS (chart y) = 0 := by
    change χ (chart.symm (chart y)) = 0
    rw [chart.symm_apply_apply, image_eq_zero_of_notMem_tsupport hy]
  simp only [err, periodicTerminalAnnularCutoffLowError, hZero, zero_smul]

set_option maxHeartbeats 2200000 in
/-- Pairing the actual annular low commutator against the continuous adjoint
    representative gives integrable spatial slices and continuous scalar work. -/
theorem SolvesOn.integrable_terminalAnnularCutoffLowError_pairing
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (hCenter : ContinuousOn center (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b)) :
    let χS (x : Space) := χ (chart.symm x)
    let g (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))
    (∀ t ∈ Icc a b, Integrable (g t)) ∧ ContinuousOn (fun t => ∫ y, g t y) (Icc a b) := by
  intro χS g
  let J := Icc a b
  let S := J ×ˢ (univ : Set V)
  obtain ⟨hErr, hZero⟩ := hu.continuousOn_terminalAnnularCutoffLowError
    (M := M) hab scale O F center hTime hF hCenter χ hχ
  have hRead : ContinuousOn (fun q : ℝ × V => complexPacketRealVelocity (Ψ (q.2, q.1))) S :=
    complexPacketRealVelocity.continuous.comp_continuousOn
      (hΨ.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hq => ⟨mem_univ _, hq.1⟩))
  have hg : ContinuousOn g.uncurry S := continuousOn_finset_sum Finset.univ fun i _ =>
    ((continuous_apply i).comp_continuousOn hRead).mul ((continuous_apply i).comp_continuousOn hErr)
  have hOutside (t : ℝ) (y : V) (hy : y ∉ tsupport χ) : g t y = 0 := by
    have hz : periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t) = 0 :=
      hZero t y hy
    simp only [g, hz, dotVelocity, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  exact ⟨fun t ht => integrable_of_compact_continuousOn_zero_off hχc
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨ht, mem_univ y⟩))
      (fun y hy => hOutside t y hy),
    continuousOn_integral_of_compact_support hχc hg fun t y _ hy => hOutside t y hy⟩

set_option maxHeartbeats 2000000 in
/-- The same annular low projection commutator has a continuous spatial packet
    and an order-minus-three time coordinate on the original chart interval. -/
theorem SolvesOn.exists_terminalAnnularCutoffLowError_packet
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (hCenter : ContinuousOn center (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    let χS (x : Space) := χ (chart.symm x)
    let err (q : ℝ × V) := periodicTerminalAnnularCutoffLowError M scale origin O F center
      χS u (chart q.2, q.1)
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    ∃ L : ℝ → Packet, ContinuousOn L (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, L t y = complexAffineVelocity (err (t, y))) ∧
      MemLp (fun t => negativeBesselSnapshot 3 (by norm_num) (L t)) (4 / 3) μ := by
  intro χS err μ
  obtain ⟨hErr, hZero⟩ := hu.continuousOn_terminalAnnularCutoffLowError
    (M := M) hab scale O F center hTime hF hCenter χ hχ
  let g (q : ℝ × V) := complexAffineVelocityCLM (err q)
  have hGzero (t : ℝ) (y : V) (hy : y ∉ tsupport χ) : g (t, y) = 0 := by
    have hz : err (t, y) = 0 := hZero t y hy
    change complexAffineVelocityCLM (err (t, y)) = 0
    rw [hz, map_zero]
  obtain ⟨L, hL, hRep⟩ := exists_continuous_packet_of_joint_continuous_compactSupport
    χ hχc g (complexAffineVelocityCLM.continuous.comp_continuousOn hErr) (fun t _ => hGzero t)
  refine ⟨L, hL, hRep, ?_⟩
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top)
  have hμ : ∀ᵐ t ∂μ, t ∈ Icc a b :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
      (fun _ ht => Ioc_subset_Icc_self ht)
  let N : Packet →L[ℝ] Packet :=
    @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num)
  let g₃ (t : ℝ) : Packet := N (L t)
  have hCont : ContinuousOn g₃ (Icc a b) := N.continuous.comp_continuousOn hL
  have hMeas : AEStronglyMeasurable g₃ (μ.restrict (Icc a b)) :=
    hCont.aestronglyMeasurable measurableSet_Icc
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at hMeas
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  exact MemLp.of_bound hMeas C (hμ.mono (fun t ht => hC t ht))

#print axioms SolvesOn.integrable_terminalAnnularCutoffLowError_pairing
#print axioms SolvesOn.exists_terminalAnnularCutoffLowError_packet

end NavierStokes
