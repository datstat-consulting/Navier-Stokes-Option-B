import PeriodicRecordedAffineWeightedAnnularCoreMomentum
import RootMatchedMaskMomentum
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

namespace WeightedAnnularCutoffChart

/-- The reference covector field obtained by undoing the affine frame. The
    normalized scale, translated center, and sampled weights are unchanged. -/
noncomputable def referenceSlice (d : WeightedAnnularCutoffChart) (y : V) : Space :=
  d.cutoff (chart.symm ((d.frame d.time).symm (chart y))) •
    ((d.scale : ℝ)⁻¹ • d.weightedVelocity d.time ((d.scale : ℝ)⁻¹ • chart y + d.center d.time))

/-- Time derivative of the reference field. Both the inverse spatial cutoff
    and the sampled annular weight contribute their rates. -/
noncomputable def referenceMomentum (d : WeightedAnnularCutoffChart) (y : V) : Space :=
  let t := d.time
  let Fᵢ := (d.frame t).symm.toContinuousLinearMap
  let Y := chart.symm (Fᵢ (chart y))
  let Y' := chart.symm ((-(Fᵢ.comp ((d.frameRate t).comp Fᵢ))) (chart y))
  let X := (d.scale : ℝ)⁻¹ • chart y + d.center t
  let v := d.weightedVelocity t
  let c := d.coefficients t
  let signalRate := d.clockRate • periodicTerminalWeightedSectionRead d.modes (d.weight t)
      (fourierRhs d.viscosity c) X + periodicTerminalWeightedSectionRead d.modes (d.weightRate t) c X +
      fderiv ℝ v X (d.centerRate t)
  fderiv ℝ d.cutoff Y Y' • ((d.scale : ℝ)⁻¹ • v X) + d.cutoff Y • ((d.scale : ℝ)⁻¹ • signalRate)

theorem referenceSlice_eq_transpose (d : WeightedAnnularCutoffChart) (y : V) :
    d.referenceSlice y = spatialTranspose (d.frame d.time).symm.toContinuousLinearMap
      (d.slice ((d.frame d.time).symm (chart y))) := by
  unfold referenceSlice slice cutoffOneForm oneForm cutoffSpace position parabolic
  simp only [Function.comp_apply, parabolicFrame_apply,
    ContinuousLinearEquiv.apply_symm_apply, parabolicFrame_toCLM, map_smul,
    ContinuousLinearMap.smul_apply, spatialTranspose_symm_apply]

theorem ae_referenceSlice_of_packet (d : WeightedAnnularCutoffChart) (U : Packet)
    (hdet : LinearMap.det (affineEuclideanFrame (d.frame d.time)).toLinearEquiv.toLinearMap = 1)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (d.slice (chart y))) :
    ∀ᵐ y ∂vol, affinePacketCovectorPullback (affineEuclideanFrame (d.frame d.time)).symm
      (affine_frame_det_symm_eq_one _ hdet) (affineFrameInverseTranspose (d.frame d.time)).symm U y =
      complexAffineVelocity (d.referenceSlice y) := by
  let A := affineEuclideanFrame (d.frame d.time)
  let D := affineFrameInverseTranspose (d.frame d.time)
  let hAi := affine_frame_det_symm_eq_one A hdet
  have h : ∀ᵐ y ∂vol, U (A.symm y) = complexAffineVelocity (d.slice (chart (A.symm y))) :=
    (affine_measurePreserving_of_det_one A.symm hAi).quasiMeasurePreserving.tendsto_ae.eventually hU
  filter_upwards [coeFn_affinePacketCovectorPullback A.symm hAi D.symm U, h] with y hy hu
  change affinePacketCovectorPullback A.symm hAi D.symm U y = complexAffineVelocity (d.referenceSlice y)
  rw [hy, ContinuousLinearEquiv.symm_symm, hu, affineFrameInverseTranspose_apply_real,
    d.referenceSlice_eq_transpose]
  rfl

end WeightedAnnularCutoffChart

set_option maxRecDepth 2800 in
set_option maxHeartbeats 4800000 in
/-- The moving inverse cutoff and the weighted Fourier modes jointly give a
    differentiable L² packet in the reference frame on the entire chart interval. -/
theorem SolvesOn.exists_periodicSampledAnnular_referencePacket
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (O : Finset WaveVector) (m : V → ℝ) (hm : ContDiff ℝ 1 m)
    (χ : V → ℝ) (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) :
    let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
    ∃ V₀ G₀ : ℝ → Packet, ContinuousOn G₀ (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, V₀ t y = complexAffineVelocity ((d t).referenceSlice y)) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, G₀ t y = complexAffineVelocity ((d t).referenceMomentum y)) ∧
      ∀ t ∈ Icc a b, HasDerivAt V₀ (G₀ t) t := by
  intro d
  let J := Icc a b
  let K := J ×ˢ (univ : Set V)
  let clock := physicalTime scale origin
  let σ := (scale : ℝ)⁻¹ ^ 2
  let F' (t : ℝ) := (d t).frameRate t
  let center' (t : ℝ) := (d t).centerRate t
  let c (t : ℝ) := (d t).coefficients t
  let g (t : ℝ) := (d t).weight t
  let dg (t : ℝ) := (d t).weightRate t
  let X (q : ℝ × V) := (scale : ℝ)⁻¹ • chart q.2 + center q.1
  let Y (q : ℝ × V) := chart.symm ((F q.1).symm (chart q.2))
  let inverseRate (t : ℝ) := -((F t).symm.toContinuousLinearMap.comp
    ((F' t).comp (F t).symm.toContinuousLinearMap))
  let Y' (q : ℝ × V) := chart.symm (inverseRate q.1 (chart q.2))
  let signal (q : ℝ × V) := periodicTerminalWeightedSectionRead O (g q.1) (c q.1) (X q)
  let signalRate (q : ℝ × V) :=
    σ • periodicTerminalWeightedSectionRead O (g q.1) (fourierRhs ν (c q.1)) (X q) +
    periodicTerminalWeightedSectionRead O (dg q.1) (c q.1) (X q) +
    fderiv ℝ (periodicTerminalWeightedSectionRead O (g q.1) (c q.1)) (X q) (center' q.1)
  let field (q : ℝ × V) := χ (Y q) • ((scale : ℝ)⁻¹ • signal q)
  let source (q : ℝ × V) := (d q.1).referenceMomentum q.2
  obtain ⟨hFderiv, hF, hFi, hF', _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν.le hM hab scale center F hclock hchart
  have hCenter : ContinuousOn center J := fun t ht => (hchart t ht).1.continuousWithinAt
  have hCenter' : ContinuousOn center' J :=
    (hu.continuousOn_periodicLowFrequencyVelocityAlongCenter hν.le hM hab scale center hclock hCenter).const_smul σ
  have hInverseRate : ContinuousOn inverseRate J := (hFi.clm_comp (hF'.clm_comp hFi)).neg
  have hTime : MapsTo (Prod.fst : ℝ × V → ℝ) K J := fun _ hq => hq.1
  have hY0 (L : ℝ → Space →L[ℝ] Space) (hL : ContinuousOn L J) :
      ContinuousOn (fun q : ℝ × V => chart.symm (L q.1 (chart q.2))) K :=
    chart.symm.continuous.comp_continuousOn
      ((hL.comp continuous_fst.continuousOn hTime).clm_apply
        (chart.continuous.comp continuous_snd).continuousOn)
  have hY : ContinuousOn Y K := hY0 _ hFi
  have hY' : ContinuousOn Y' K := hY0 inverseRate hInverseRate
  have hX : ContinuousOn X K :=
    ((chart.continuous.comp continuous_snd).continuousOn.const_smul ((scale : ℝ)⁻¹)).add
      (hCenter.comp continuous_fst.continuousOn hTime)
  have hX' : ContinuousOn (fun q : ℝ × V => center' q.1) K :=
    hCenter'.comp continuous_fst.continuousOn hTime
  have hGate (k : WaveVector) :=
    periodicAffineAnnularSymbolSample_regularity (scale : ℝ) F F' hFderiv hF' m hm k
  have hg (k : WaveVector) : ContinuousOn (fun t => g t k) J :=
    fun t ht => ((hGate k).1 t ht).continuousWithinAt
  have hdg (k : WaveVector) : ContinuousOn (fun t => dg t k) J := (hGate k).2
  let s := clock b
  have hs : s < T := (hclock ⟨hab, le_rfl⟩).2
  have hMap : MapsTo clock J (Icc 0 s) :=
    fun _ ht => ⟨(hclock ht).1, physicalTime_monotone scale origin ht.2⟩
  have hClock : Continuous clock :=
    continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  let c₀ (r : ℝ) := velocityFourierCoeff (fun x => u (x, r))
  have hc₀ (k : WaveVector) : ContinuousOn (fun r => c₀ r k) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs k
  have hc' (k : WaveVector) : ContinuousOn (fun t => c t k) J :=
    (hc₀ k).comp hClock.continuousOn hMap
  have hf (k : WaveVector) : ContinuousOn (fun t => fourierRhs ν (c t) k) J :=
    (continuousOn_fourierRhs (uniformFourierDecayOn_of_smooth_periodic_prefix
      hu.velocitySmooth hu.velocityPeriodic hs) hc₀ ν k).comp hClock.continuousOn hMap
  have hWeighted (w : ℝ → WaveVector → ℝ) (v : ℝ → WaveVector → ComplexVelocity)
      (hw : ∀ k, ContinuousOn (fun t => w t k) J) (hv : ∀ k, ContinuousOn (fun t => v t k) J) :
      ContinuousOn (fun q => periodicTerminalWeightedSectionRead O (w q.1) (v q.1) (X q)) K := by
    apply continuousOn_periodicTerminalSectionRead_comp O _ X _ hX
    intro k _
    exact ((Complex.continuous_ofReal.comp_continuousOn (hw k)).smul (hv k)).comp
      continuous_fst.continuousOn hTime
  have hSection : ContinuousOn signal K := hWeighted g c hg hc'
  have hCenterDerivative : ContinuousOn (fun q : ℝ × V => fderiv ℝ
      (periodicTerminalWeightedSectionRead O (g q.1) (c q.1)) (X q) (center' q.1)) K := by
    simp only [periodicTerminalWeightedSectionRead, fderiv_periodicTerminalSectionRead_apply]
    apply continuousOn_periodicTerminalSectionRead_comp O _ X _ hX
    intro k _
    exact ((modePhase k).continuous.comp_continuousOn hX').smul
      (((Complex.continuous_ofReal.comp_continuousOn (hg k)).smul (hc' k)).comp
        continuous_fst.continuousOn hTime)
  have hSectionRate : ContinuousOn signalRate K :=
    (((hWeighted g _ hg hf).const_smul σ).add (hWeighted dg c hdg hc')).add hCenterDerivative
  have hCut := hχ.continuous.comp_continuousOn hY
  have hCutRate := ((hχ.continuous_fderiv one_ne_zero).comp_continuousOn hY).clm_apply hY'
  have hField : ContinuousOn field K := hCut.smul (hSection.const_smul _)
  have hSource : ContinuousOn source K :=
    (hCutRate.smul (hSection.const_smul ((scale : ℝ)⁻¹))).add
      (hCut.smul (hSectionRate.const_smul ((scale : ℝ)⁻¹)))
  let push (q : ℝ × V) := chart.symm (F q.1 (chart q.2))
  have hPush : ContinuousOn push (J ×ˢ tsupport χ) := by
    apply (chart.symm.continuous.comp_continuousOn _)
    exact (hF.comp continuous_fst.continuousOn (fun _ hq => hq.1)).clm_apply
      (chart.continuous.comp continuous_snd).continuousOn
  have hCompact : IsCompact (push '' (J ×ˢ tsupport χ)) :=
    (isCompact_Icc.prod hc).image_of_continuousOn hPush
  obtain ⟨R, hR⟩ := hCompact.isBounded.subset_closedBall (0 : V)
  let R₀ := max R 1
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ _)
  let cutoff : ContDiffBump (0 : V) := ⟨R₀, R₀ + 1, hR₀, lt_add_one _⟩
  have hSupport (t : ℝ) (ht : t ∈ J) (y : V) (hy : y ∉ tsupport (cutoff : V → ℝ)) :
      Y (t, y) ∉ tsupport χ := by
    intro h
    have heq : push (t, Y (t, y)) = y := by
      change chart.symm (F t (chart (chart.symm ((F t).symm (chart y))))) = y
      rw [chart.apply_symm_apply, (F t).apply_symm_apply, chart.symm_apply_apply]
    have hBall := hR (show y ∈ push '' (J ×ˢ tsupport χ) from ⟨(t, Y (t, y)), ⟨ht, h⟩, heq⟩)
    have hone : cutoff y = 1 := cutoff.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) hBall)
    exact hy (subset_tsupport _ (by rw [Function.mem_support, hone]; exact one_ne_zero))
  have hDerivative (t : ℝ) (ht : t ∈ J) (y : V) :
      HasDerivWithinAt (fun r => field (r, y)) (source (t, y)) J t := by
    have hYt : HasDerivWithinAt (fun r => Y (r, y)) (Y' (t, y)) J t := by
      have h := (affineFrame_symm_hasDerivWithinAt (hFderiv t ht)).clm_apply
        (hasDerivWithinAt_const t J (chart y))
      exact chart.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
        (by simpa only [map_zero, add_zero] using h)
    have hGateDeriv (k : WaveVector) (hk : k ∈ O) :
        HasDerivWithinAt (fun r => (g r k : ℂ) • c r k)
          ((((σ : ℂ) • fun k => (g t k : ℂ) • fourierRhs ν (c t) k) +
            (fun k => (dg t k : ℂ) • c t k)) k) J t := by
      have hCoeff := (hu.hasDerivWithinAt_velocityFourierCoeff_Icc hν hs (hMap ht) k).scomp
        t (physicalTime_hasDerivAt scale origin t).hasDerivWithinAt hMap
      have hGate := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t ((hGate k).1 t ht)
      apply hasDerivWithinAt_pi.mpr
      intro i
      have h := hGate.mul ((hasDerivWithinAt_pi.mp hCoeff) i)
      convert h using 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofRealCLM_apply, Function.comp_apply]
      change (σ : ℂ) * ((g t k : ℂ) * fourierRhs ν (c t) k i) + (dg t k : ℂ) * c t k i =
        (dg t k : ℂ) * c t k i + (g t k : ℂ) * ((σ : ℂ) * fourierRhs ν (c t) k i)
      ring
    have hXt : HasDerivWithinAt (fun r => X (r, y)) (center' t) J t :=
      (hchart t ht).1.const_add ((scale : ℝ)⁻¹ • chart y)
    have hSec := hasDerivWithinAt_periodicTerminalSectionRead_along O hGateDeriv hXt
    rw [periodicTerminalSectionRead_add, periodicTerminalSectionRead_real_smul] at hSec
    have hSec' : HasDerivWithinAt (fun r => signal (r, y)) (signalRate (t, y)) J t := hSec
    have hχt := (hχ.differentiable (by norm_num) (Y (t, y))).hasFDerivAt.comp_hasDerivWithinAt t hYt
    change HasDerivWithinAt (fun r => field (r, y))
      (fderiv ℝ χ (Y (t, y)) (Y' (t, y)) • ((scale : ℝ)⁻¹ • signal (t, y)) +
        χ (Y (t, y)) • ((scale : ℝ)⁻¹ • signalRate (t, y))) J t
    rw [add_comm]
    exact hχt.smul (hSec'.const_smul ((scale : ℝ)⁻¹))
  obtain ⟨V₀, G₀, hG₀, hV₀, hSourceRep, hDeriv⟩ :=
    exists_packet_timeDerivative_of_compactSupported_realField hab cutoff cutoff.hasCompactSupport
      field source hField hSource
      (fun t ht y hy => by simp only [field, image_eq_zero_of_notMem_tsupport (hSupport t ht y hy), zero_smul])
      (fun t ht y hy => by
        change fderiv ℝ χ (Y (t, y)) (Y' (t, y)) • ((scale : ℝ)⁻¹ • signal (t, y)) +
          χ (Y (t, y)) • ((scale : ℝ)⁻¹ • signalRate (t, y)) = 0
        simp only [image_eq_zero_of_notMem_tsupport (hSupport t ht y hy),
          fderiv_of_notMem_tsupport ℝ (hSupport t ht y hy), ContinuousLinearMap.zero_apply, zero_smul, add_zero])
      (fun t ht y _ => hDerivative t ht y)
  exact ⟨V₀, G₀, hG₀, hV₀, hSourceRep, hDeriv⟩

#print axioms WeightedAnnularCutoffChart.ae_referenceSlice_of_packet
#print axioms SolvesOn.exists_periodicSampledAnnular_referencePacket

set_option maxRecDepth 2800 in
set_option maxHeartbeats 2400000 in
/-- The paper's affine transport cancellation on the actual weighted packet.
    The inverse pullback of the moving masked path has derivative equal to
    the fixed reference mask applied to the inverse-pulled input derivative. -/
theorem SolvesOn.exists_periodicSampledAnnular_movingMask_derivative
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (hvol : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (O : Finset WaveVector) (m : V → ℝ) (hm : ContDiff ℝ 1 m)
    (χ : V → ℝ) (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (n : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (U : ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol,
      U t y = complexAffineVelocity
        ((WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u).slice (chart y))) :
    let J := Icc a b
    let E (t : ℝ) := F (projIcc a b hab t)
    let A (t : ℝ) := affineEuclideanFrame (E t)
    let D (t : ℝ) := affineFrameInverseTranspose (E t)
    let hdet (t : ℝ) : LinearMap.det (A t).toLinearEquiv.toLinearMap = 1 :=
      (det_affineEuclideanFrame_eq _).trans (hvol _ (projIcc a b hab t).property)
    let toReference (t : ℝ) := affinePacketCovectorPullback (A t).symm
      (affine_frame_det_symm_eq_one _ (hdet t)) (D t).symm
    let Q (t : ℝ) := transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (D t) n ψ hψ
    let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
    ∃ dU : ℝ → Packet, ContinuousOn dU J ∧ ∀ t ∈ J,
      (∀ᵐ y ∂vol, dU t y = complexAffineVelocity ((d t).referenceMomentum y)) ∧
      HasDerivWithinAt (fun s => toReference s (U s)) (dU t) J t ∧
      HasDerivWithinAt (fun s => toReference s (Q s (U s)))
        (referenceProjectedShortTimeAntiWick n ψ hψ (dU t)) J t := by
  intro J E A D hdet toReference Q d
  obtain ⟨V₀, dU, hdU, hV₀, hSourceRep, hDeriv⟩ :=
    hu.exists_periodicSampledAnnular_referencePacket hν hM hab scale F center hclock hchart O m hm χ hχ hc
  have hReference (t : ℝ) (ht : t ∈ J) : toReference t (U t) = V₀ t := by
    have hE : E t = F t := congrArg F (congrArg Subtype.val (projIcc_of_mem hab ht))
    have hD : LinearMap.det (affineEuclideanFrame ((d t).frame (d t).time)).toLinearEquiv.toLinearMap = 1 :=
      (det_affineEuclideanFrame_eq _).trans (hvol t ht)
    have hRep := (d t).ae_referenceSlice_of_packet (U t) hD (hU t ht)
    have hEq : toReference t (U t) = affinePacketCovectorPullback
        (affineEuclideanFrame ((d t).frame (d t).time)).symm (affine_frame_det_symm_eq_one _ hD)
        (affineFrameInverseTranspose ((d t).frame (d t).time)).symm (U t) := by
      unfold toReference A D
      congr 1 <;> rw [hE] <;> rfl
    rw [hEq]
    apply Lp.ext
    filter_upwards [hRep, hV₀ t ht] with y h₁ h₂
    exact h₁.trans h₂.symm
  have hFreq (t : ℝ) (ξ : V) : D t (affineFrequencyCovector ξ) =
      affineFrequencyCovector ((A t).symm.toContinuousLinearMap.adjoint ξ) :=
    affineFrameInverseTranspose_frequency (E t) ξ
  have hForward (t : ℝ) (ht : t ∈ J) :
      affinePacketCovectorPullback (A t) (hdet t) (D t) (V₀ t) = U t := by
    rw [← hReference t ht]
    exact affinePacketCovectorPullback_inverse_apply (A t).symm
      (affine_frame_det_symm_eq_one _ (hdet t)) (D t).symm (U t)
  refine ⟨dU, hdU, fun t ht => ⟨hSourceRep t ht, ?_, ?_⟩⟩
  · exact ((hDeriv t ht).hasDerivWithinAt).congr hReference (hReference t ht)
  · have h := hasDerivWithinAt_transportedAffineProjectedShortTimeAntiWick_in_reference_frame
      hdet hFreq n ψ hψ (J := J) (hDeriv t ht).hasDerivWithinAt
    exact h.congr (fun s hs => congrArg (fun w => toReference s (Q s w)) (hForward s hs).symm)
      (congrArg (fun w => toReference t (Q t w)) (hForward t ht).symm)

#print axioms SolvesOn.exists_periodicSampledAnnular_movingMask_derivative

end NavierStokes
