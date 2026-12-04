import PeriodicRecordedAffineAnnularAdjointWorkBalance
import PeriodicRecordedAffineAnnularPlateauShellSplit
import PeriodicRecordedAffineAnnularPlateauVelocityPayment
import PeriodicRecordedAffineAnnularCellWidthShellPressure
import PeriodicRecurrentAnnularBufferedMetricPayment
import PeriodicRecurrentAnnularAdjointLowDebit
import PeriodicAffineAnnularGatedSourceBound
import PeriodicAffineOwnedThreeWorkWindow
import AffineFixedWidthDriftPlateau

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet := (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 8500000 in
/-- The physical-width last-lower balance on a selected seeded prefix
    yields a dissipation debit or the exact owned high-source hit. The
    terminal cutoff packet, output section and affine chart stay fixed. -/
theorem SolvesOn.exists_annular_plateau_lastLower_charge_of_seededPrefix
    {K : Set V} (hK : IsCompact K)
    {T ν Rseed lo hi ratio R₀ E κ width terminal lower upper innerRad gap rout W : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hlo : 0 < lo) (hhi : hi < 768 * Rseed) (hRatio : 0 < ratio) (hR₀ : 0 ≤ R₀)
    (hE : 0 ≤ E) (hκ : 0 ≤ κ) (hWidth : 0 ≤ width) (hTerminal : 0 ≤ terminal) (hFront : lower < upper)
    (hInner : 0 < innerRad) (hKinner : ∀ ξ ∈ K, innerRad ≤ ‖ξ‖) (hGap : 0 < gap)
    (hRout : 0 ≤ rout) (hKball : K ⊆ Metric.closedBall (0 : V) rout) (hW : 0 < W)
    (χ₀ : Space → ℝ) (hχ₀ : ContDiff ℝ ∞ χ₀) (hc : HasCompactSupport χ₀) (hχ₁ : ∀ x, |χ₀ x| ≤ 1)
    (C : Packet →L[ℝ] Packet) (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    let d := (upper - lower) / 4
    ∃ Wdrift > (0 : ℝ), ∃ ζ₀ : Space → ℝ,
      ContDiff ℝ ∞ ζ₀ ∧ HasCompactSupport ζ₀ ∧ (∀ x, |ζ₀ x| ≤ 1) ∧
      (∀ a > (0 : ℝ), ∀ x ∈ tsupport (scaledCutoff (a / W) χ₀), scaledCutoff (a / Wdrift) ζ₀ x = 1) ∧
      ∃ Λroot ≥ (1 : ℝ), ∃ Λscale ≥ (1 : ℝ), ∃ pay > (0 : ℝ), ∃ bound > (0 : ℝ),
      ∀ {r s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
        {seeds : Finset WaveVector}
        {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
        {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
        {ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent},
        ret.SeedEnergyBound terminal → active ⊆ ret.events → r ∈ Ico 0 T → s < T →
        recurrentAnnularSeedEnvelope Rseed root ⊆ seeds → Λroot ≤ root →
      ∀ {hitPhys : ℝ}, hitPhys ∈ Ioo r s →
        (∀ t ∈ Icc r hitPhys,
          root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) →
      ∀ (scale : ℝˣ), Λscale ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root → R₀ * (scale : ℝ) ≤ hi * root →
      ∀ {a b q origin ρ : ℝ}, q ∈ Ioo a b → b - q ≤ width → lo * root ≤ ρ →
      ∀ (O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) →
        (∀ n ∈ O, ρ ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ R₀ * (scale : ℝ)) →
      ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space),
        let J := Icc a b
        let clock := physicalTime scale origin
        let M := (scale : ℝ) ^ (5 / 9 : ℝ)
        let par := parabolicFrame (fun _ => scale) F
        let χS := scaledCutoff ((scale : ℝ) / W) χ₀
        let ζ : V → ℝ := scaledCutoff ((scale : ℝ) / Wdrift) ζ₀ ∘ chart
        let Uphys := affineOneForm clock center par (periodicTerminalAnnularForward O u)
        MapsTo clock J (Icc r hitPhys) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
          ((scale : ℝ)⁻¹ ^ 2) center F J →
        (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
        (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ J, tsupport χS ⊆ affinePosition scale (center t) (F t) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
        (∀ t ∈ J, ∀ n ∈ O, ∀ ξ ∉ K, gap ≤ ‖ξ -
          (periodicAffineEuclideanLinearPart scale (F t)).adjoint (euclideanWaveVector n)‖) →
      ∀ (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ),
      ∀ (A Dop : ℝ → Packet →L[ℝ] Packet) (z Ubase : ℝ → Packet) (φ : Packet),
        let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        let w (t : ℝ) := L (z t)
        ContinuousOn A J → (∀ t ∈ J, HasDerivWithinAt z ((A t).adjoint (z t)) J t) →
        (∀ t ∈ J, z t ∈ packetFourierBand K) →
        (∀ t ∈ J, ∀ᵐ y ∂vol, Ubase t y = complexAffineVelocity (χS (chart y) • Uphys (chart y, t))) →
        ‖φ‖ ≤ 1 →
        (∀ t ∈ J, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
          Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        upper ≤ |⟪Ubase b, w b⟫_ℝ| → |⟪Ubase q, w q⟫_ℝ| = lower →
        (∀ t ∈ J, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
          (𝓕 (Dop t v) : Packet) ξ =
            ((ν * (-affineMetricDiffusionSymbol (affineEuclideanFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ) →
        (letI : CompleteSpace (packetFourierBand K) :=
            (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
          let P := (packetFourierBand K).starProjection
          let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
          let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
            (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp
              (F t).toContinuousLinearMap)
          let D (t : ℝ) := affineCompactBandDrift hK C
            (periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M (F t) (center t) (fun x => u (x, clock t)))
          ∀ t ∈ J, (A t).adjoint (z t) = Dop t (z t) + P (L
            (-(G t).adjoint ((S t).adjoint (L (P (z t)))) +
              (G t).adjoint ((D t).adjoint (L (P (z t))))))) →
        pay * (scale : ℝ)⁻¹ ≤ (dissipationMeasure T ν cell u (Ioc (clock q) (clock b))).toReal ∨
        ∃ Ψ : V × ℝ → C³,
          ContinuousOn Ψ (univ ×ˢ J) ∧
          (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
          let high (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
            (periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t))
          ∃ g : ℝ → PhysicalPeriodicSource,
            OwnedHighConvectionSourceHitData hu scale origin q b M bound d high g ∧
            (∀ t m, m.1.1 + m.2.1 ∉ O → physicalPeriodicSourceBasis.repr (g t) m = 0) ∧
            ∃ g₀ : ℝ → PhysicalPeriodicSource, g = physicalAnnularOutputProjection O ∘ g₀ ∧
              ∀ t ∈ J, AffineHighDerivativeSourceBundle scale (F t) (center t)
                (fun x => χS x • complexPacketRealVelocity (Ψ (chart.symm x, t)))
                {n | M < frequencyMagnitude n} (g₀ t) := by
  intro d
  have hd : 0 < d := div_pos (sub_pos.mpr hFront) (by norm_num)
  have hd₂ : 0 < d / 2 := half_pos hd
  let Z := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  let Olo := lo / ratio
  have hOlo : 0 < Olo := div_pos hlo hRatio
  let Ohi := max 1 R₀
  have hOhi : 1 ≤ Ohi := le_max_left _ _
  obtain ⟨Wdrift, hWd, ζ₀, hζ₀, hζ₀c, hζ₀₁, hPlateau⟩ := exists_fixedWidthDriftCutoff_plateau hc hW
  have hLowThreshold := @SolvesOn.exists_abs_terminalAnnularCutoffLowError_work_lt_of_seededPrefix_of_oneCell
    T ν Rseed lo hi ratio R₀ E κ width (d / 2) terminal u₀ u p hu
    hν.le hlo hhi hRatio hR₀ hE hκ hd₂ hTerminal
  obtain ⟨Λroot, hΛroot, Λlow, hΛlow, hLow⟩ := hLowThreshold
  have hMetricThreshold :=
    @RecurrentBlockBandExit.RegeneratedRetest.exists_abs_periodicTerminalAnnular_cutoff_metricLeakage_lt_of_maskPrefix_of_driftCutoff
      T ν terminal u₀ u p hu hν.le hTerminal K hK innerRad gap W Wdrift Ohi E ratio 1 Z width (d / 2)
      hInner hKinner hGap hW hWd hOhi hE hRatio.le zero_le_one hZ hd₂ χ₀ hχ₀ hc ζ₀ hζ₀ hζ₀c hζ₀₁ C hC
  obtain ⟨Λmetric, hΛmetric, hMetric⟩ := hMetricThreshold
  have hCoeffData :=
    @SolvesOn.exists_periodicAffine_heatFloor_cellWidth_metric_coefficients T ν E 1 Wdrift u₀ u p
      hu hν.le hE zero_le_one hWd ζ₀ hζ₀ hζ₀c hζ₀₁ K hK C
  obtain ⟨_, _, _, _, _, _, M₀, hM₀, B₀, hB₀, hCoeff⟩ := hCoeffData
  have hχC1 : ContDiff ℝ 1 χ₀ := hχ₀.of_le (by simp)
  have hPressureData :=
    @SolvesOn.exists_cellWidth_annularPressureShell_debit T ν Olo Ohi W u₀ u p
      hu hν hOlo hOhi hW χ₀ hχC1 hc
  obtain ⟨Cp, hCp, hPressure⟩ := hPressureData
  have hVelocityData :=
    @SolvesOn.exists_cellWidth_annularPlateauVelocityShell_debit T ν Olo E W M₀ u₀ u p
      hu hν hOlo hE hW hM₀ χ₀ hχ₀ hc
  obtain ⟨Cv, hCv, hVelocity⟩ := hVelocityData
  have hDCont : Continuous (fderiv ℝ χ₀) := hχC1.continuous_fderiv one_ne_zero
  obtain ⟨D₀, hD₀⟩ := hc.exists_bound_of_continuousOn hDCont.continuousOn
  let D₁ := max 0 D₀
  have hD₁ : 0 ≤ D₁ := le_max_left _ _
  have hDχ (x : Space) : ‖fderiv ℝ χ₀ x‖ ≤ D₁ := by
    by_cases hx : x ∈ tsupport χ₀
    · exact (hD₀ x hx).trans (le_max_right _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      exact hD₁
  have hProjectedData :=
    @exists_scaledCutoffAdjoint_annularHighSourceBound K hK Olo E hOlo hE χ₀ hχC1 hχ₁ D₁ hD₁ hDχ
  obtain ⟨Cprojected, hCprojected, hProj⟩ := hProjectedData
  let Λscale := max (max Λlow Λmetric) W
  let Btest := Z ^ 2 * width
  let bound := 1 + Real.sqrt (Cprojected * Btest)
  have hBound : 0 < bound := by dsimp only [bound]; positivity
  have hBudget : Cprojected * Btest ≤ bound ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ Cprojected * Btest from by dsimp only [Btest]; positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) 2
  let pPay := ν * (d / 2) / (1 + Cp * Z)
  let vPay := ν * (d / 2) ^ 2 / (max 1 width * (1 + (Cv * Z) ^ 2))
  let pay := min pPay vPay
  have hPay : 0 < pay := by
    apply lt_min
    · dsimp only [pPay]; positivity
    · have hWidth' : 0 < max 1 width := zero_lt_one.trans_le (le_max_left _ _)
      dsimp only [vPay]; positivity
  refine ⟨Wdrift, hWd, ζ₀, hζ₀, hζ₀c, hζ₀₁, (fun a ha => hPlateau (a := a) ha), Λroot, hΛroot, Λscale,
    hΛlow.trans ((le_max_left _ _).trans (le_max_left _ _)), pay, hPay, bound, hBound, ?_⟩
  intro r s root B floor charge detector testConstant aboveTestConstant ledger payment seeds original regs basePoint
    ret active hSeed hActive hr hs hBorn hRoot hitPhys hHit hPrefix scale hLarge hCompare hUpper
    a b q origin ρ hq hShort hρ O hO hOBand F center corner cell J clock M par χS ζ Uphys
    hClockPrefix hChart hDet hFrame hCell hFreqGuard hζ hζc A Dop z Ubase φ L w hA hz hBand hUbase hφ hDecay
    hEnd hCross hDop hFormula
  let x : ℝ := scale
  have hl : Λlow ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hLarge
  have hm : Λmetric ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hLarge
  have hScale : 1 ≤ x := hΛlow.trans hl
  have hx : 0 < x := zero_lt_one.trans_le hScale
  have hWidthScale : W ≤ x := (le_max_right (max Λlow Λmetric) W).trans hLarge
  have hRadius : 1 ≤ x / W := (le_div_iff₀ hW).mpr (by simpa only [one_mul] using hWidthScale)
  let χV : V → ℝ := χS ∘ chart
  let Jscale : Space →L[ℝ] Space := (x / W)⁻¹ • ContinuousLinearMap.id ℝ Space
  have hχSsmooth : ContDiff ℝ ∞ χS := hχ₀.comp Jscale.contDiff
  have hχScompact : HasCompactSupport χS := hasCompactSupport_scaledCutoff hc (div_pos hx hW)
  have hχV : ContDiff ℝ ∞ χV := hχSsmooth.comp chart.contDiff
  have hχVc : HasCompactSupport χV := hχScompact.comp_homeomorph chart.toHomeomorph
  have hχV₁ (y : V) : |χV y| ≤ 1 := hχ₁ ((x / W)⁻¹ • chart y)
  have hχS : (fun x : Space => χV (chart.symm x)) = χS := by
    funext y
    exact congrArg χS (chart.apply_symm_apply y)
  have hPlateau' : ∀ y ∈ tsupport χS, ζ (chart.symm y) = 1 := by
    intro y hy
    change scaledCutoff (x / Wdrift) ζ₀ (chart (chart.symm y)) = 1
    rw [chart.apply_symm_apply]
    exact hPlateau (a := x) hx y hy
  have hCell' (t : ℝ) (ht : t ∈ J) : tsupport (fun y : Space => χV (chart.symm y)) ⊆
      affinePosition scale (center t) (F t) ⁻¹' {y : Space | ∀ i, y i ∈ Ioc (corner t i) (corner t i + 1)} := by
    rw [hχS]
    exact hCell t ht
  have hFloor (n : WaveVector) (hn : n ∈ O) : Olo * x ≤ frequencyMagnitude n := by
    calc
      _ ≤ Olo * (ratio * root) := mul_le_mul_of_nonneg_left hCompare hOlo.le
      _ = lo * root := by dsimp only [Olo]; field_simp [hRatio.ne'] <;> ring
      _ ≤ ρ := hρ
      _ ≤ _ := (hOBand n hn).1
  have hOCap (n : WaveVector) (hn : n ∈ O) : frequencyMagnitude n ≤ Ohi * x :=
    (hOBand n hn).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)
  have hNoZero : (0 : WaveVector) ∉ O := by
    intro h
    have hPos := (mul_pos hOlo hx).trans_le (hFloor 0 h)
    simp [frequencyMagnitude, waveLengthSq] at hPos
  have hM : 1 ≤ M := Real.one_le_rpow hScale (by norm_num)
  have hMcut : M ≤ 1 * x ^ (5 / 9 : ℝ) := by simp only [M, x, one_mul, le_rfl]
  have hab : a < b := hq.1.trans hq.2
  have hSub : Icc q b ⊆ J := Icc_subset_Icc_left hq.1.le
  have hQ : q ∈ J := ⟨hq.1.le, hq.2.le⟩
  have hB : b ∈ J := ⟨hab.le, le_rfl⟩
  have hClock : MapsTo clock J (Ico 0 T) := fun t ht =>
    ⟨hr.1.trans (hClockPrefix ht).1, ((hClockPrefix ht).2.trans_lt hHit.2).trans hs⟩
  have hClock' : MapsTo clock (Icc q b) (Ico 0 T) := fun t ht => hClock (hSub ht)
  have hChart' : SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun y => u (y, clock t)))
      (x⁻¹ ^ 2) center F (Icc q b) := fun t ht =>
    ⟨(hChart t (hSub ht)).1.mono hSub, (hChart t (hSub ht)).2.mono hSub⟩
  have hRegular := @SolvesOn.periodicLowFrequencyChart_frame_regularity T ν origin M a b u₀ u p hu
    hν.le hM hab.le scale center F hClock hChart
  obtain ⟨_, hF, hFinv, _, _⟩ := hRegular
  have hCenter : ContinuousOn center J := fun t ht => (hChart t ht).1.continuousWithinAt
  have hNormDecay := @affineDualMetric_decay_norm_uniform a b κ E hE F z φ hφ hB hFrame hDecay
  have hZCap (t : ℝ) (ht : t ∈ J) : ‖z t‖ ≤ Z := by
    have hExp : Real.exp (-κ * (b - t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (sub_nonneg.mpr ht.2))
    exact (hNormDecay.2 t ht).trans (mul_le_of_le_one_right hZ hExp)
  have hCoef (t : ℝ) (ht : t ∈ J) := hCoeff (clock t) (hClock ht) scale hScale M hM hMcut
    (F t) (hFrame t ht).1 (hFrame t ht).2 (center t) hζ hζc
  let Dcap := M₀ * x ^ (17 / 18 : ℝ)
  let Ecap := B₀ * x ^ (-(1 / 18 : ℝ))
  have hDcap : 0 ≤ Dcap := by dsimp only [Dcap]; positivity
  have hEcap : 0 ≤ Ecap := by dsimp only [Ecap]; positivity
  have hWorkData := @SolvesOn.exists_periodicTerminalAnnular_cutoff_adjoint_work_balance_with_driftCutoff
    K hK T ν M origin a b u₀ u p hu hν hM hab scale O F center hClock hChart χV hχV hχVc ζ hζ hζc A hA z hz hBand
    C hC Dcap Ecap hDcap hEcap (fun t ht => (hCoef t ht).2.2.2.1) (fun t ht => (hCoef t ht).2.2.2.2) Dop hDop hFormula
  obtain ⟨U, Ψ, sz, _, hΨ, hU, hRep, hsz, _, _, _, hLeakC, _, hWork⟩ := hWorkData
  have hΨ' : ContinuousOn Ψ (univ ×ˢ Icc q b) := hΨ.mono fun _ ht => ⟨ht.1, hSub ht.2⟩
  have hUeq (t : ℝ) (ht : t ∈ J) : U t = Ubase t := by
    apply Lp.ext
    filter_upwards [hU t ht, hUbase t ht] with y hy hy₀
    refine hy.trans ?_
    simpa only [hχS] using hy₀.symm
  have hU' (t : ℝ) (ht : t ∈ J) : ∀ᵐ y ∂vol,
      U t y = complexAffineVelocity (χV y • Uphys (chart y, t)) := by
    rw [hUeq t ht]
    exact hUbase t ht
  let high (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t))
  let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (periodicTerminalAnnularCutoffShellSourceWithDriftCutoff ν M scale origin O F center χS
      (fun y => ζ (chart.symm y)) u (chart y, t))
  let low (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))
  have hLowBound := hLow (ret := ret) (active := active)
    hSeed hActive hr hs hBorn hRoot hHit hPrefix scale hl hCompare hUpper hq.2.le hShort hρ
    O hO hOBand F center corner (fun _ ht => hClockPrefix (hSub ht))
    (fun t ht => hDet t (hSub ht)) (fun t ht => hFrame t (hSub ht)) χV hχV.continuous hχVc hχV₁
    (fun t ht => hCell' t (hSub ht)) z φ hφ (fun t ht => hDecay t (hSub ht)) Ψ hΨ'
    (fun t ht => hRep t (hSub ht))
  have hLowSmall : |∫ t in q..b, low t| < d / 2 := by
    simpa only [hχS] using hLowBound.2.2
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
  let S (t : ℝ) := affineFramePacketStretch (F t) (x⁻¹ ^ 2 •
    (fderiv ℝ (periodicLowFrequencyVelocity M (fun y => u (y, clock t))) (center t)).comp
      (F t).toContinuousLinearMap)
  let drift (t : ℝ) := periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M (F t) (center t) (fun y => u (y, clock t))
  let D (t : ℝ) := affineCompactBandDrift hK C (drift t)
  let leak := affineMetricLeakageFamilyTrace P C G S D U sz (fun (_ : Unit) => w) drift ()
  have hLeakSmall : |∫ t in q..b, leak t| < d / 2 :=
    hMetric (ret := ret) (active := active)
      hSeed hActive hr.1 hs hHit hPrefix scale hm hCompare hM hMcut O hLowBound.1 hNoZero hO hOCap
      hClockPrefix F center corner hFrame hDet hFreqGuard hCell hζ hζc U z sz hU'
      (fun t ht => ⟨hBand t ht, hZCap t ht⟩) hsz hLeakC q hQ hShort
  have hSmall : |∫ t in q..b, leak t| + |∫ t in q..b, low t| < d := by
    linarith only [hLeakSmall, hLowSmall]
  have hBal : ⟪Ubase b, w b⟫_ℝ - ⟪Ubase q, w q⟫_ℝ =
      (∫ t in q..b, high t) + (∫ t in q..b, shell t) + ((∫ t in q..b, leak t) + ∫ t in q..b, low t) := by
    simpa only [hχS, hUeq b hB, hUeq q hQ] using hWork q hQ
  have hFront' : upper - lower ≤ |⟪Ubase b, w b⟫_ℝ| - |⟪Ubase q, w q⟫_ℝ| := by
    rw [hCross]
    exact sub_le_sub_right hEnd _
  rcases scalar_threeWork_charge hFront' hBal with hsHit | hlHit | hhHit
  · left
    have hPlateauV : ∀ y ∈ tsupport (χV ∘ chart.symm), ζ (chart.symm y) = 1 := by
      change ∀ y ∈ tsupport (fun y : Space => χV (chart.symm y)), ζ (chart.symm y) = 1
      rw [hχS]
      exact hPlateau'
    let Δlow (t : ℝ) := parabolicAffineRemainderDrift x (F t)
      (periodicLowFrequencyVelocity M (fun y => u (y, clock t))) (center t)
    let Ph := affinePressure clock center par (periodicTerminalAnnularForwardPressure O u)
    let vel (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (fderiv ℝ χS (chart y) (Δlow t (chart y)) • Uphys (chart y, t) -
        ν • affineDiffusionCutoffError (F t) χS Uphys (chart y, t))
    let prs (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (((x⁻¹ ^ 2) * Ph (chart y, t)) • (fun i => fderiv ℝ χS (chart y) (basis i)))
    obtain ⟨hVel, hPrs, hSplit⟩ := hu.continuousOn_periodicTerminalAnnular_plateauShell_split hν.le hM
      hq.2.le scale O F center hClock' hChart' χV hχV hχVc ζ hζ.continuous hPlateauV Ψ hΨ'
    have hVel' : ContinuousOn vel (Icc q b) := by simpa only [hχS] using hVel
    have hPrs' : ContinuousOn prs (Icc q b) := by simpa only [hχS] using hPrs
    have hVint : IntervalIntegrable vel volume q b := hVel'.intervalIntegrable_of_Icc hq.2.le
    have hPint : IntervalIntegrable prs volume q b := hPrs'.intervalIntegrable_of_Icc hq.2.le
    have hSplitInt : (∫ t in q..b, shell t) = (∫ t in q..b, vel t) + ∫ t in q..b, prs t := by
      rw [← intervalIntegral.integral_add hVint hPint]
      apply intervalIntegral.integral_congr
      intro t ht
      simpa only [hχS] using hSplit t (by simpa only [uIcc_of_le hq.2.le] using ht)
    have hSum : d ≤ |∫ t in q..b, vel t| + |∫ t in q..b, prs t| := by
      apply (hsHit.trans_eq (congrArg abs hSplitInt)).trans
      exact abs_add_le _ _
    let μ := (dissipationMeasure T ν cell u (Ioc (clock q) (clock b))).toReal
    by_cases hvHit : d / 2 ≤ |∫ t in q..b, vel t|
    · have hCapRho (t : ℝ) (ht : t ∈ Icc q b) (i : Fin 3) (y : V) : |drift t i y| ≤ M₀ * x := by
        have hp : x ^ (17 / 18 : ℝ) ≤ x :=
          (Real.rpow_le_rpow_of_exponent_le hScale (by norm_num : (17 / 18 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x)
        exact ((hCoef t (hSub ht)).2.2.2.1 i y).trans (mul_le_mul_of_nonneg_left hp hM₀)
      have hPaid := hVelocity scale hScale (q := q) (b := b) (origin := origin) (M := M) (Z := Z) (d := d / 2)
        hq.2 hZ hd₂ hClock' O hO hFloor F center corner cell (fun t ht => hFrame t (hSub ht))
        (fun t ht => hDet t (hSub ht)) (fun t ht => hCell t (hSub ht)) ζ hζ hζc hPlateau' hCapRho
        z Ψ (fun t ht => hZCap t (hSub ht)) hΨ' (fun t ht => hRep t (hSub ht))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.2.le).mp hVint) hvHit
      change pay * x⁻¹ ≤ μ
      refine (mul_le_mul_of_nonneg_right (min_le_right pPay vPay) (inv_nonneg.mpr hx.le)).trans ?_
      refine (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hx.le)).trans hPaid
      dsimp only [vPay]
      have hDen : 0 < (b - q) * (1 + (Cv * Z) ^ 2) :=
        mul_pos (sub_pos.mpr hq.2) (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hDen
        (mul_le_mul_of_nonneg_right (hShort.trans (le_max_right _ _)) (by positivity))
    · have hpHit : d / 2 ≤ |∫ t in q..b, prs t| := by linarith only [hSum, lt_of_not_ge hvHit]
      have hPaid := hPressure scale hScale (q := q) (b := b) (origin := origin) (M := M) (Z := Z)
        hq.2.le hM hZ hClock' O (fun n hn => ⟨hFloor n hn, hOCap n hn⟩) F center corner cell hChart'
        (fun t ht => hDet t (hSub ht)) (fun t ht => hCell t (hSub ht))
        z Ψ (fun t ht => hZCap t (hSub ht)) hΨ' (fun t ht => hRep t (hSub ht))
      have hPPr : ν * |∫ t in q..b, prs t| ≤ Cp * Z * μ := hPaid.2
      have hPPay : pPay ≤ μ := by
        apply (div_le_iff₀ (by positivity : 0 < 1 + Cp * Z)).mpr
        have hInc : Cp * Z * μ ≤ (1 + Cp * Z) * μ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ENNReal.toReal_nonneg
        exact ((mul_le_mul_of_nonneg_left hpHit hν.le).trans hPPr).trans
          (hInc.trans_eq (mul_comm _ _))
      change pay * x⁻¹ ≤ μ
      refine (mul_le_mul_of_nonneg_right (min_le_left pPay vPay) (inv_nonneg.mpr hx.le)).trans ?_
      exact (mul_le_of_le_one_right (by dsimp only [pPay]; positivity) (inv_le_one_of_one_le₀ hScale)).trans hPPay
  · exact (hSmall.not_ge (hlHit.trans (abs_add_le _ _))).elim
  · right
    have hw (t : ℝ) (ht : t ∈ J) : w t ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand _ K (hBand t ht)
    have hwCap (t : ℝ) (ht : t ∈ J) : ‖w t‖ ≤ Z :=
      ((L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z t)).trans_eq (one_mul _)).trans (hZCap t ht)
    have hwCont : ContinuousOn w J := L.continuous.comp_continuousOn fun t ht => (hz t ht).continuousWithinAt
    have hwInt : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume q b :=
      ((hwCont.mono hSub).norm.pow 2).intervalIntegrable_of_Icc hq.2.le
    have hwBudget : (∫ t in q..b, ‖w t‖ ^ 2) ≤ Btest := by
      calc
        _ ≤ ∫ _ in q..b, Z ^ 2 := intervalIntegral.integral_mono_on hq.2.le hwInt intervalIntegrable_const
          (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hwCap t (hSub ht)) 2)
        _ = Z ^ 2 * (b - q) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hShort (sq_nonneg _)
    obtain ⟨Craw, hCraw, hRaw⟩ := exists_cutoffAdjointHighSourceBound hK hRout hKball hE χV hχV hχVc
    have hProj' (t : ℝ) (ht : t ∈ J) (g₀ : PhysicalPeriodicSource)
        (hg : AffineHighDerivativeSourceBundle scale (F t) (center t)
          (fun y => χV (chart.symm y) • complexPacketRealVelocity (Ψ (chart.symm y, t)))
          {n | M < frequencyMagnitude n} g₀) :
        x ^ 2 * ‖physicalAnnularOutputProjection O g₀‖ ^ 2 ≤ Cprojected * ‖w t‖ ^ 2 := by
      have hΨt : Continuous (fun y : V => Ψ (y, t)) := continuousOn_univ.mp
        (hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _, ht⟩))
      refine hProj hScale hRadius O hFloor (F t) (hFrame t ht).1 (hFrame t ht).2 (hDet t ht)
        (center t) (corner t) (hCell t ht) (w t) (hw t ht) (fun y => Ψ (y, t)) hΨt (hRep t ht)
        {n | M < frequencyMagnitude n} g₀ ?_
      simpa only [hχS] using hg
    have hHighHit : d < |∫ t in q..b, high t| := by
      exact (by dsimp only [d]; linarith only [hFront] : d < (upper - lower) / 2).trans_le hhHit
    have hOwned := @SolvesOn.exists_cutoffAdjoint_owned_annularHighSource_firstCrossing_of_projectedBudget
      K hK rout E T ν M origin a b q M Craw Cprojected Btest bound d hRout hKball
      hE u₀ u p hu O χV hχV hχVc hCraw hRaw hCprojected scale hScale hq le_rfl
      F hF hFinv hFrame hDet center hCenter corner hCell' hClock
      (fun t ht => (hu.velocityFourierCoeff_zero_eq_initial hν (hClock ht)).trans hmean)
      w hw Ψ hΨ hRep (fun t ht g hg _ => hProj' t ht g hg) hwInt hwBudget hBound hBudget hd
      (by simpa only [hχS] using hHighHit)
    refine ⟨Ψ, hΨ, hRep, ?_⟩
    simpa only [hχS] using hOwned

#print axioms SolvesOn.exists_annular_plateau_lastLower_charge_of_seededPrefix

end NavierStokes
