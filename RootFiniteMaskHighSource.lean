import RootFiniteMaskResidualTest
import RootLocalResidualTransposition
import RootPacketRealProjection
import PeriodicAffineCutoffFixedIntervalSource
import PeriodicAffineHighConvectionContinuity
import PeriodicAffineHighSourceWindowBound
import PeriodicAffinePhysicalWorkIntervalTimeChange

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : NormedSpace ℝ Packet := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem norm_rootFiniteMaskHigh_readout_le
    {E : ℝ} (F : Space ≃L[ℝ] Space) (hF : ‖F.toContinuousLinearMap‖ ≤ E)
    (hFi : ‖F.symm.toContinuousLinearMap‖ ≤ E) (u : Packet) :
    ‖rootPacketRealProjection (affinePhysicalLeray (affineFrameInverseTranspose F) u)‖ ≤
      ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2 * ‖u‖ := by
  let D := affineFrameInverseTranspose F
  let A := ‖complexAffineOperator‖ * ‖spatialTranspose‖
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg complexAffineOperator) (norm_nonneg spatialTranspose)
  have hInner : ‖D.toContinuousLinearMap‖ ≤ A * E :=
    (norm_affineFrameInverseTranspose_le F).trans (mul_le_mul_of_nonneg_left hFi hA)
  have hOuter : ‖D.symm.toContinuousLinearMap‖ ≤ A * E :=
    (norm_affineFrameInverseTranspose_inv_le F).trans (mul_le_mul_of_nonneg_left hF hA)
  have hLeray := (affinePhysicalLeray D).le_of_opNorm_le (norm_affinePhysicalLeray_le D) u
  have hReal := rootPacketRealProjection.le_of_opNorm_le norm_rootPacketRealProjection_le_one
    (affinePhysicalLeray D u)
  rw [one_mul] at hReal
  refine hReal.trans (hLeray.trans ?_)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hOuter hInner (norm_nonneg _) ((norm_nonneg D.symm.toContinuousLinearMap).trans hOuter))
    (norm_nonneg u)

private theorem rootRegistryTest_detector_square_budget
    {a b B : ℝ} (hab : a ≤ b)
    (test : Lp Packet 4 ((volume : Measure ℝ).restrict (Ioc a b)))
    (φ z : ℝ → Packet) (hTest : ‖test‖ = 1)
    (hRep : test =ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] φ)
    (hφ : Continuous φ) (hz : Continuous z)
    (hNorm : ∀ t ∈ Icc a b, ‖z t‖ ≤ B * ‖φ t‖) :
    (∫ t in Ioc a b, ‖z t‖ ^ 2) ≤ B ^ 2 * Real.sqrt (b - a) := by
  rw [← intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ t in a..b, B ^ 2 * ‖φ t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hab
        ((hz.norm.pow 2).continuousOn.intervalIntegrable_of_Icc hab)
        (((hφ.norm.pow 2).const_mul _).continuousOn.intervalIntegrable_of_Icc hab)
      intro t ht
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hNorm t ht) 2
    _ = B ^ 2 * (∫ t in a..b, ‖φ t‖ ^ 2) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_sq_rootSmoothResidualTimeTest_le hab test hRep hTest) (sq_nonneg _)

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 6000000 in
/-- The high-convection sector of a signed finite root mask transposes the
    original unit registry test to the physical derivative kernel on the
    same chart and interval, with a scale-uniform square budget. -/
theorem SolvesOn.exists_finiteRootMask_owned_highSource_pairing
    {T ν R E : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hPartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    (hR : 0 ≤ R) (hKball : K ⊆ Metric.closedBall (0 : V) R) (hE : 0 ≤ E)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (s : ℝ) (hs : 0 ≤ s) :
    let B := ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
    ∃ C ≥ (0 : ℝ), ∀ {a b M lower origin : ℝ}, a ≤ b → 1 ≤ M → lower ≤ M →
      ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
      ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
      let J := Icc a b
      let clock := physicalTime scale origin
      MapsTo clock J (Ico 0 T) →
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
        ((scale : ℝ)⁻¹ ^ 2) center F J →
      (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
      (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
      (∀ t ∈ J, tsupport (fun x : Space => χ (chart.symm x)) ⊆
        affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
      ∀ (mask : ℝ → ι → V × V → ℝ) (hm : ∀ t j, Measurable (mask t j))
        (hm₁ : ∀ t j z, |mask t j z| ≤ 1),
      (∀ j ∈ I, ∀ z, ContinuousOn (fun t => mask t j z) J) →
      let μ := (volume : Measure ℝ).restrict (Ioc a b)
      ∀ test : Lp Packet 4 μ, test ∈ rootSmoothResidualTimeTests μ →
      let Q (t : ℝ) := finiteRootVelocity I p hp hb ψ hψ (mask t) (hm t) (hm₁ t)
      let L (t : ℝ) := rootPacketRealProjection.comp (affinePhysicalLeray (affineFrameInverseTranspose (F t)))
      let H (t : ℝ) (y : V) := periodicAffineLowCutoffHighConvection M scale origin F center
        (fun x => χ (chart.symm x)) u (chart y, t)
      ∃ (high : ℝ → Packet) (g : ℝ → PhysicalPeriodicSource) (Ψ : V × ℝ → C³) (φ : ℝ → Packet),
        let source := normalizedFourierSourceAt hu zero_lt_one 0
        let G (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q)
        let work (t : ℝ) (v : Packet) :=
          ⟪negativeBesselSnapshot s hs (L t (Q t (high t))), v⟫_ℝ
        (∀ t ∈ J, ∀ᵐ y ∂vol, high t y = complexAffineVelocity (H t y)) ∧
        ((test : ℝ → Packet) =ᵐ[μ] φ) ∧ ContinuousOn Ψ (univ ×ˢ J) ∧
        (∀ t ∈ J, AffineHighDerivativeSourceBundle scale (F t) (center t)
          (fun x => χ (chart.symm x) • complexPacketRealVelocity (Ψ (chart.symm x, t)))
          {n | M < frequencyMagnitude n} (g t)) ∧
        (∀ t ∈ J, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
          physicalPeriodicSourceBasis.repr (g t) m = 0) ∧
        (∃ hG : MemLp G 2 (ownershipTimeMeasure (clock a) (clock b)),
          ‖hG.toLp G‖ ^ 2 ≤ C * (B ^ 2 * Real.sqrt (b - a))) ∧
        (∀ t ∈ J, work t (φ t) = (⟪g t, source (clock t)⟫_ℂ).re) ∧
        (∫ q in Ioc (clock a) (clock b), (⟪G q, source q⟫_ℂ).re) =
          ∫ t in Ioc a b, work t (test t) := by
  intro B
  have hB : 0 ≤ B := sq_nonneg _
  have hConstant := @exists_cutoffAdjointHighSourceBound K hK R E hR hKball hE χ hχ hc
  obtain ⟨C, hC, hSourceBound⟩ := hConstant
  refine ⟨C, hC, ?_⟩
  intro a b M lower origin hab hM hLower scale hScale F center corner J clock hTime hChart hFrame hDet hCell
    mask hm hm₁ hMask μ test hTest Q L H
  obtain ⟨hUnit, φ, hφRep, _, hφSmooth⟩ := hTest
  have hφ : Continuous φ := hφSmooth.continuous
  have ha : a ∈ J := ⟨le_rfl, hab⟩
  have hb' : b ∈ J := ⟨hab, le_rfl⟩
  have hRegular := @SolvesOn.periodicLowFrequencyChart_frame_regularity T ν origin M a b u₀ u π
    hu hν.le hM hab scale center F hTime hChart
  obtain ⟨_, hF, hFi, _, _⟩ := hRegular
  have hCenter : ContinuousOn center J := fun t ht => (hChart t ht).1.continuousWithinAt
  have hLeray := @continuousOn_affineFramePhysicalLeray J F hF hFi
  have hL : ContinuousOn L J :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ => rootPacketRealProjection) J).clm_comp hLeray
  let clip (t : ℝ) : J := projIcc a b hab t
  have hClip : Continuous clip := continuous_projIcc
  have hClipEq (t : ℝ) (ht : t ∈ J) : (clip t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem hab ht)
  let A (t : ℝ) := mask (clip t)
  let Lstrip (t : ℝ) : Packet →L[ℝ] Packet := L (clip t)
  have hAD (j : ι) (hj : j ∈ I) (z : V × V) : Continuous (fun t : ℝ => A t j z) :=
    (hMask j hj z).restrict.comp hClip
  have hLstrip : Continuous Lstrip := hL.restrict.comp hClip
  have hReadout (t : ℝ) (v : Packet) : ‖Lstrip t v‖ ≤ B * ‖v‖ :=
    norm_rootFiniteMaskHigh_readout_le (F (clip t))
      (hFrame _ (clip t).property).1 (hFrame _ (clip t).property).2 v
  have hAMeas (t : ℝ) (j : ι) : Measurable (A t j) := hm (clip t) j
  have hAAmp (t : ℝ) (j : ι) (z : V × V) : |A t j z| ≤ 1 := hm₁ (clip t) j z
  let cap (_ : ℝ) := B
  have hCap (t : ℝ) : 0 ≤ cap t := hB
  have hDetectInitial := @exists_finiteRootMask_residual_physical_test ℝ ι _ _
    I p hp hb hPartition ψ hψ
  have hDetectBand := @hDetectInitial A hAMeas hAAmp hAD K hK hOff s hs
  have hDetect := hDetectBand Lstrip hLstrip cap hCap hReadout φ hφ
  obtain ⟨Z, Ψ, hZ, hzBand, hzNorm, hΨ, hzRep, _, hPhysical⟩ := hDetect
  have hZBand (t : ℝ) (_ht : t ∈ J) : Z t ∈ packetFourierBand K :=
    hzBand t
  have hZRep (t : ℝ) (_ht : t ∈ J) : (fun y => Ψ (y, t)) =ᵐ[vol] (Z t : V → C³) :=
    hzRep t
  have hZNorm (t : ℝ) (_ht : t ∈ J) : ‖Z t‖ ≤ B * ‖φ t‖ := hzNorm t
  have hZInt : IntervalIntegrable (fun t => ‖Z t‖ ^ 2) volume a b :=
    (hZ.norm.pow 2).continuousOn.intervalIntegrable_of_Icc hab
  have hZBudget := @rootRegistryTest_detector_square_budget a b B hab test φ Z
    hUnit hφRep hφ hZ hZNorm
  have hMean (t : ℝ) (ht : t ∈ J) :
      velocityFourierCoeff (fun x => u (x, clock t)) 0 = 0 :=
    (hu.velocityFourierCoeff_zero_eq_initial hν (hTime ht)).trans hmean
  have hΨStrip : ContinuousOn Ψ (univ ×ˢ J) := hΨ.continuousOn
  have hSource := @SolvesOn.exists_cutoffAdjoint_fixedSource_on_interval_with_kernel K hK
    R E a b T ν M origin a b lower hR hKball hE u₀ u π hu χ hχ hc C hC hSourceBound
    scale hScale ha hb' hab hLower F hF hFi hFrame hDet center hCenter corner hCell
    hTime hMean Z hZBand Ψ hΨStrip hZRep hZInt
  obtain ⟨g, hgPoint, hgSupport, hgMem, hgKernel, hgPair⟩ := hSource
  have hBudget := @norm_sq_physicalTime_source_window_le_square_budget a b origin a b C
    (B ^ 2 * Real.sqrt (b - a)) scale hScale ha hb' hab hC Packet _ Z g hgPoint hZInt hZBudget hgMem
  have hHigh := @SolvesOn.continuousOn_periodicAffine_highConvection
    T ν M origin a b u₀ u π hu hν.le hM hab scale F center hTime hChart χ hχ.continuous
  obtain ⟨hHighCont, hHighSupport⟩ := hHigh
  have hHighRep (t : ℝ) (ht : t ∈ J) :
      ∃ f : Packet, ∀ᵐ y ∂vol, f y = complexAffineVelocity (H t y) := by
    have hSlice : Continuous (H t) := continuousOn_univ.mp
      (hHighCont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht, mem_univ _⟩))
    let f (y : V) := complexAffineVelocityCLM (H t y)
    have hCont : Continuous f := complexAffineVelocityCLM.continuous.comp hSlice
    have hSupp : HasCompactSupport f := hc.mono' (fun y hy => by
      by_contra hn
      have hZero : H t y = 0 := hHighSupport t ht y hn
      exact hy (by change complexAffineVelocityCLM (H t y) = 0; rw [hZero, map_zero]))
    have hMem : MemLp f 2 vol := hCont.memLp_of_hasCompactSupport hSupp
    exact ⟨hMem.toLp f, hMem.coeFn_toLp⟩
  choose r hr using hHighRep
  let high (t : ℝ) := r (projIcc a b hab t) (projIcc a b hab t).property
  have hRep (t : ℝ) (ht : t ∈ J) : ∀ᵐ y ∂vol, high t y = complexAffineVelocity (H t y) := by
    simpa only [high, projIcc_of_mem hab ht] using hr t ht
  let source := normalizedFourierSourceAt hu zero_lt_one 0
  let work (t : ℝ) (v : Packet) := ⟪negativeBesselSnapshot s hs (L t (Q t (high t))), v⟫_ℝ
  have hWork (t : ℝ) (ht : t ∈ J) : work t (φ t) = (⟪g t, source (clock t)⟫_ℂ).re := by
    have hSlice := hPhysical t (high t) (H t) (hRep t ht)
    let read (r : ℝ) : ℝ := ⟪negativeBesselSnapshot s hs (L r (Q r (high t))), φ t⟫_ℝ
    have hEqClip : read (clip t) = read t := congrArg read (hClipEq t ht)
    exact hEqClip.symm.trans (hSlice.trans (hgPair t ht))
  refine ⟨high, g, Ψ, φ, hRep, hφRep, hΨStrip, hgKernel, hgSupport, ⟨hgMem, hBudget⟩, hWork, ?_⟩
  have hClockPair := @integral_physicalTime_source_eq_work_on_interval a b origin a b scale hScale ha hb' hab
    (fun t => work t (φ t)) g source hWork
  exact hClockPair.trans (integral_congr_ae (hφRep.symm.mono fun t ht => congrArg (work t) ht))

#print axioms SolvesOn.exists_finiteRootMask_owned_highSource_pairing

end NavierStokes
