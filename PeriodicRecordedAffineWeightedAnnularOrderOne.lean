import PeriodicRecordedAffineWeightedAnnularCoreMomentum
import CompactFieldOrderOneContinuity
import RootPhysicalFourierResidualPairing

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The smooth compactly supported representative of the weighted annular slice. -/
noncomputable def WeightedAnnularCutoffChart.sliceSchwartz (d : WeightedAnnularCutoffChart)
    (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff) : 𝓢(V, C³) :=
  rootPhysicalTestSchwartz (d.smooth_slice hχ) ((hc.comp_homeomorph chart.symm.toHomeomorph).smul_right)

theorem WeightedAnnularCutoffChart.sliceSchwartz_apply (d : WeightedAnnularCutoffChart)
    (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff) (y : V) :
    d.sliceSchwartz hχ hc y = complexAffineVelocity (d.slice (chart y)) := rfl

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 3000 in
/-- The moving finite Fourier section and its spatial derivative have the
    same continuous mode coefficients, with one phase factor on each mode. -/
private theorem continuousOn_weightedCutoff_gradient {I : Set ℝ} (O : Finset WaveVector)
    (B : ℝ → Space →L[ℝ] Space) (center : ℝ → Space) (c : ℝ → WaveVector → ComplexVelocity)
    (hB : ContinuousOn B I) (hc : ContinuousOn center I)
    (hmodes : ∀ k ∈ O, ContinuousOn (fun t => c t k) I)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (i : Fin 3) :
    let field (t : ℝ) (y : V) := complexAffineVelocity
      (χ y • spatialTranspose (B t) (periodicTerminalSectionRead O (c t) (B t (chart y) + center t)))
    ContinuousOn (fun q : ℝ × V => fderiv ℝ (field q.1) q.2 (e i)) (I ×ˢ univ) := by
  intro field
  let J := I ×ˢ (univ : Set V)
  let X (q : ℝ × V) := B q.1 (chart q.2) + center q.1
  let dir (t : ℝ) := B t (chart (e i))
  let W (q : ℝ × V) := spatialTranspose (B q.1) (periodicTerminalSectionRead O (c q.1) (X q))
  let DW (q : ℝ × V) := spatialTranspose (B q.1)
    (periodicTerminalSectionRead O (fun k => modePhase k (dir q.1) • c q.1 k) (X q))
  let grad (q : ℝ × V) := complexAffineVelocityCLM
    (χ q.2 • DW q + fderiv ℝ χ q.2 (e i) • W q)
  have hTime : MapsTo (Prod.fst : ℝ × V → ℝ) J I := fun _ hq => hq.1
  have hBq := hB.comp continuous_fst.continuousOn hTime
  have hX : ContinuousOn X J :=
    (hBq.clm_apply (chart.continuous.comp continuous_snd).continuousOn).add
      (hc.comp continuous_fst.continuousOn hTime)
  have hDir : ContinuousOn dir I := hB.clm_apply continuousOn_const
  have hTranspose := spatialTranspose.continuous.comp_continuousOn hBq
  have hW : ContinuousOn W J := hTranspose.clm_apply
    (continuousOn_periodicTerminalSectionRead_comp O _ X
      (fun k hk => (hmodes k hk).comp continuous_fst.continuousOn hTime) hX)
  have hDW : ContinuousOn DW J := by
    apply hTranspose.clm_apply
    apply continuousOn_periodicTerminalSectionRead_comp O _ X _ hX
    intro k hk
    exact (((modePhase k).continuous.comp_continuousOn hDir).smul (hmodes k hk)).comp
      continuous_fst.continuousOn hTime
  have hCut := (hχ.continuous.comp continuous_snd).continuousOn (s := J)
  have hCutDeriv : ContinuousOn (fun q : ℝ × V => fderiv ℝ χ q.2 (e i)) J :=
    (((hχ.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const).continuousOn
  have hGrad : ContinuousOn grad J :=
    complexAffineVelocityCLM.continuous.comp_continuousOn ((hCut.smul hDW).add (hCutDeriv.smul hW))
  apply hGrad.congr
  intro q _
  let f (y : V) := W (q.1, y)
  have hpos : HasFDerivAt (fun y : V => X (q.1, y)) ((B q.1).comp chart.toContinuousLinearMap) q.2 :=
    ((B q.1).comp chart.toContinuousLinearMap).hasFDerivAt.add_const (center q.1)
  have hread : HasFDerivAt (periodicTerminalSectionRead O (c q.1))
      (fderiv ℝ (periodicTerminalSectionRead O (c q.1)) (X (q.1, q.2))) (X (q.1, q.2)) :=
    ((smooth_periodicTerminalSectionRead O (c q.1)).differentiable (by simp) _).hasFDerivAt
  have hreadComp := hread.comp q.2 hpos
  have hf : HasFDerivAt f
      ((spatialTranspose (B q.1)).comp ((fderiv ℝ (periodicTerminalSectionRead O (c q.1)) (X q)).comp
        ((B q.1).comp chart.toContinuousLinearMap))) q.2 := by
    have h := (spatialTranspose (B q.1)).hasFDerivAt.comp q.2 hreadComp
    exact h
  have hDiff := ((hχ.differentiable (by simp) q.2).hasFDerivAt.smul hf)
  have h := (complexAffineVelocityCLM.hasFDerivAt.comp q.2 hDiff).fderiv
  change fderiv ℝ (fun y => complexAffineVelocityCLM (χ y • f y)) q.2 (e i) = grad q
  change fderiv ℝ (fun y => complexAffineVelocityCLM (χ y • f y)) q.2 = _ at h
  rw [h]
  change complexAffineVelocityCLM
    (χ q.2 • spatialTranspose (B q.1)
      (fderiv ℝ (periodicTerminalSectionRead O (c q.1)) (X q) (dir q.1)) +
      fderiv ℝ χ q.2 (e i) • W q) = grad q
  rw [fderiv_periodicTerminalSectionRead_apply]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3300 in
/-- Any order-one coordinate of the actual weighted annular packet is
    continuous on the regular chart interval, including an order-one coordinate
    obtained by lowering the order-two coordinate in the signed source balance. -/
theorem SolvesOn.continuousOn_periodicSampledAnnular_representedOrderOne
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (O : Finset WaveVector) (m : V → ℝ) (hm : ContDiff ℝ 1 m)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (U z₁ : ℝ → Packet)
    (hUc : ContinuousOn U (Icc a b)) :
    let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
    (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity ((d t).slice (chart y))) →
    (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (z₁ t)) → ContinuousOn z₁ (Icc a b) := by
  intro d hU hz₁
  let J := Icc a b
  let clock := physicalTime scale origin
  let B (t : ℝ) := (parabolicFrame (fun _ => scale) F t).toContinuousLinearMap
  let c (t : ℝ) (k : WaveVector) := (((d t).weight t k : ℝ) : ℂ) • (d t).coefficients t k
  let field (q : ℝ × V) := complexAffineVelocity (χ q.2 • spatialTranspose (B q.1)
    (periodicTerminalSectionRead O (c q.1) (B q.1 (chart q.2) + center q.1)))
  let f (t : ℝ) := (d t).sliceSchwartz hχ hc
  obtain ⟨hFderiv, hF, _, hF', _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  have hB : ContinuousOn B J := by
    simpa only [B, parabolicFrame_toCLM] using hF.const_smul ((scale : ℝ)⁻¹)
  have hC : ContinuousOn center J := fun t ht => (hchart t ht).1.continuousWithinAt
  have hGate (k : WaveVector) := periodicAffineAnnularSymbolSample_regularity (scale : ℝ) F _ hFderiv hF' m hm k
  have hs : clock b < T := (hclock ⟨hab, le_rfl⟩).2
  have hMap : MapsTo clock J (Icc 0 (clock b)) :=
    fun _ ht => ⟨(hclock ht).1, physicalTime_monotone scale origin ht.2⟩
  have hClock : Continuous clock :=
    continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  have hModes (k : WaveVector) (_ : k ∈ O) : ContinuousOn (fun t => c t k) J := by
    have hWeight : ContinuousOn (fun t => (d t).weight t k) J :=
      fun t ht => ((hGate k).1 t ht).continuousWithinAt
    have hCoeff : ContinuousOn (fun t => (d t).coefficients t k) J :=
      (hu.continuousOn_velocityFourierCoeff hs k).comp hClock.continuousOn hMap
    exact (Complex.continuous_ofReal.comp_continuousOn hWeight).smul hCoeff
  have hf (t : ℝ) (_ : t ∈ J) (y : V) : f t y = field (t, y) := by
    change f t y = complexAffineVelocity ((d t).slice (chart y))
    exact (d t).sliceSchwartz_apply hχ hc y
  have hUeq (t : ℝ) (ht : t ∈ J) : U t = (f t).toLp 2 vol := by
    apply Lp.ext
    filter_upwards [hU t ht, (f t).coeFn_toLp 2 vol] with y hy hfy
    exact hy.trans (((d t).sliceSchwartz_apply hχ hc y).symm.trans hfy.symm)
  refine continuousOn_orderOneCoordinate_of_compact_field χ hc field f U z₁ hUc ?_ ?_ hf hUeq hz₁
  · intro t _ y hy
    unfold field
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact map_zero complexAffineVelocityCLM
  · intro i
    exact continuousOn_weightedCutoff_gradient O B center c hB hC hModes χ hχ i

#print axioms SolvesOn.continuousOn_periodicSampledAnnular_representedOrderOne

end NavierStokes
