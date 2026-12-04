import PeriodicRecurrentAnnularPlateauLastLowerCharge
import PeriodicRecurrentRegisteredBufferedOneCellCrossing
import PeriodicAffineHeatFloorCellWidthAdjoint
import PeriodicAffineCellWidthCutoff

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "MatrixMap" => (C³ →L[ℂ] C³)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 8500000 in
/-- The exact registered annular detector determines the terminal packet
    for its fixed-width adjoint. The selected last-lower suffix pays
    physical dissipation or yields its owned projected high-source hit. -/
theorem SolvesOn.exists_registered_plateau_payment_or_ownedHighSource
    {T ν r terminal Rseed lo hi loShell hiShell ratio R₀ E L frontier : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hTerminal : 0 ≤ terminal)
    (hlo : 0 < lo) (hhi : hi < 768 * Rseed) (hLoShell : 0 < loShell) (hHiShell : 0 < hiShell)
    (hRatio : 0 < ratio) (hR₀ : 0 ≤ R₀) (hE : 0 ≤ E) (hL : 0 ≤ L) (hFrontier : 0 < frontier)
    (χ₀ : Space → ℝ) (hχ₀ : ContDiff ℝ ∞ χ₀) (hc : HasCompactSupport χ₀)
    (hχBound : ∀ x, χ₀ x ∈ Icc (0 : ℝ) 1) (hχOne : ∀ x, ‖x‖ ≤ 1 → χ₀ x = 1) :
    ∃ W ≥ (1 : ℝ), ∃ K : Set V, IsCompact K ∧ ∃ rout ≥ (0 : ℝ), K ⊆ Metric.closedBall 0 rout ∧
    ∃ Λroot ≥ (1 : ℝ), ∃ Λscale ≥ (1 : ℝ), ∃ d > (0 : ℝ), ∃ pay > (0 : ℝ), ∃ bound > (0 : ℝ),
    ∀ {s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
      {seeds : Finset WaveVector}
      {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
      {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
      {ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent},
      ret.SeedEnergyBound terminal → active ⊆ ret.events → s < T →
      recurrentAnnularSeedEnvelope Rseed root ⊆ seeds → Λroot ≤ root →
    ∀ {qPhys hit : ℝ}, qPhys ∈ Ioo r s → hit < T →
      (∀ t ∈ Icc r qPhys, root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤
        terminal / 4) →
    ∀ (scale : ℝˣ), Λscale ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root → R₀ * (scale : ℝ) ≤ hi * root →
    ∀ {ρ : ℝ}, lo * root ≤ ρ → ∀ (origin : ℝ) (O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) →
      (∀ n ∈ O, ρ ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ R₀ * (scale : ℝ)) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (cell : Space),
      let a := normalizedTime scale origin r
      let b := normalizedTime scale origin qPhys
      let J := Icc a b
      let clock := physicalTime scale origin
      let M := (scale : ℝ) ^ (5 / 9 : ℝ)
      let χ := scaledCutoff ((scale : ℝ) / W) χ₀
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
        ((scale : ℝ)⁻¹ ^ 2) center F J →
      (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
      (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
    ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ loShell * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧
        periodicDyadicScale z.1 ≤ hiShell * (scale : ℝ)) →
      (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint (center b)‖ ≤ L) →
      ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H) ⊆ O →
      AffineStrictParentAtLevel hu r hit ((scale : ℝ) * frontier) (periodicConvectionGridOwnershipInputs H, qPhys) →
    (∀ t ∈ J, tsupport χ ⊆ affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
      {y : Space | ∀ i, y i ∈ Ioc (center t i - 1 / 2) (center t i - 1 / 2 + 1)}) ∧
    ∃ q ∈ Ioo a b, clock q ∈ Ioo r qPhys ∧
      (pay * (scale : ℝ)⁻¹ ≤ (dissipationMeasure T ν cell u (Ioc (clock q) qPhys)).toReal ∨
      ∃ (z : ℝ → Packet) (Ψ : V × ℝ → C³),
        (∀ t ∈ J, z t ∈ packetFourierBand K ∧
          ‖z t‖ ≤ 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2) ∧
        ContinuousOn Ψ (univ ×ˢ J) ∧
        (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[vol]
          (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) ∧
        let high (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
          (periodicTerminalAnnularCutoffHigh M scale origin O F center χ u (chart y, t))
        ∃ g : ℝ → PhysicalPeriodicSource,
          OwnedHighConvectionSourceHitData hu scale origin q b M bound d high g ∧
          (∀ t m, m.1.1 + m.2.1 ∉ O → physicalPeriodicSourceBasis.repr (g t) m = 0) ∧
          ∃ g₀ : ℝ → PhysicalPeriodicSource, g = physicalAnnularOutputProjection O ∘ g₀ ∧
            ∀ t ∈ J, AffineHighDerivativeSourceBundle scale (F t) (center t)
              (fun x => χ x • complexPacketRealVelocity (Ψ (chart.symm x, t)))
              {n | M < frequencyMagnitude n} (g₀ t)) := by
  have hχC1 : ContDiff ℝ 1 χ₀ := hχ₀.of_le (by simp)
  have hCutData := @exists_cellWidthCutoffProjectedAdjoint_cap χ₀ hχC1 hc E hE
  obtain ⟨W, hW, _, _, hCut⟩ := hCutData
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hχ₁ (x : Space) : |χ₀ x| ≤ 1 := (abs_of_nonneg (hχBound x).1).trans_le (hχBound x).2
  let β := W⁻¹
  let Olo := lo / ratio
  have hOlo : 0 < Olo := div_pos hlo hRatio
  have hSelector :=
    @RecurrentBlockBandExit.RegeneratedRetest.exists_registered_bufferedOneCell_lastLower_of_maskPrefix_uniform
      T ν r terminal u₀ u p hu hν.le hu₀ hr hTerminal loShell hiShell L E frontier β Olo R₀ ratio
      hLoShell hHiShell hL hE hFrontier (inv_pos.mpr hWpos) hOlo hR₀
  obtain ⟨K, hK, rad, hRad, rout, hRout, gap, hGap, hBandRadii, upper, hUpper, hSelect⟩ := hSelector
  have hKinner (ξ : V) (hξ : ξ ∈ K) : rad ≤ ‖ξ‖ := (hBandRadii ξ hξ).1
  have hKouter (ξ : V) (hξ : ξ ∈ K) : ‖ξ‖ ≤ rout := (hBandRadii ξ hξ).2
  have hKball : K ⊆ Metric.closedBall 0 rout := fun ξ hξ => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hKouter ξ hξ
  let κ := periodicAffineCellWidthAdjointRate ν E rad
  have hκ : 0 < κ := periodicAffineCellWidthAdjointRate_pos hν hE hRad
  obtain ⟨Λselect, hΛselect, width, hWidth, hSelectData⟩ := hSelect κ hκ
  obtain ⟨_, _, C, _, hC⟩ := exists_packetFourierBand_sobolevOperator hK 1
  let lower := upper / 2
  have hLower : lower < upper := half_lt_self hUpper
  let d := (upper - lower) / 4
  have hd : 0 < d := div_pos (sub_pos.mpr hLower) (by norm_num)
  have hChargeData := @SolvesOn.exists_annular_plateau_lastLower_charge_of_seededPrefix K hK
    T ν Rseed lo hi ratio R₀ E κ width terminal lower upper rad gap rout W u₀ u p hu hν hmean hlo hhi hRatio hR₀
    hE hκ.le hWidth.le hTerminal hLower hRad hKinner hGap hRout hKball hWpos χ₀ hχ₀ hc hχ₁ C hC
  obtain ⟨Wdrift, hWd, ζ₀, hζ₀, hζ₀c, hζ₀₁, _, ΛchargeRoot, hΛchargeRoot,
    ΛchargeScale, hΛchargeScale, pay, hPay, bound, hBound, hCharge⟩ := hChargeData
  have hGeneratorRaw := @SolvesOn.exists_periodicAffine_heatFloor_cellWidth_backwardAdjoint_at_canonical_rate
    T ν E 1 Wdrift rad rout u₀ u p hu hν hE zero_le_one hWd hRad hRout ζ₀ hζ₀ hζ₀c hζ₀₁ K hK hKinner hKouter C hC
  obtain ⟨_, Λgen, hΛgen, hGenerator⟩ := hGeneratorRaw
  obtain ⟨Λseed, _, hAnnulus⟩ := exists_recurrentAnnularSeedEnvelope_contains_annulus_and_collar
    (γ := (5 / 9 : ℝ)) hlo hhi hRatio (by norm_num) (by norm_num)
  let Λroot := max ΛchargeRoot Λseed
  let Λscale := max (max Λselect ΛchargeScale) (max Λgen W)
  refine ⟨W, hW, K, hK, rout, hRout, hKball, Λroot, hΛchargeRoot.trans (le_max_left _ _),
    Λscale, hΛselect.trans ((le_max_left _ _).trans (le_max_left _ _)), d, hd, pay, hPay, bound, hBound, ?_⟩
  intro s root B floor charge detector testConstant aboveTestConstant ledger payment seeds original regs basePoint
    ret active hSeed hActive hs hBorn hRoot qPhys hit hHit hHitT hPrefix
    scale hLarge hCompare hCap ρ hρ origin O hO hOBand F center cell a b J clock M χ
    hChart hDet hFrame H hH hCenters hInput hEvent
  let x : ℝ := scale
  have hLargeSelect : Λselect ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hLarge
  have hLargeCharge : ΛchargeScale ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hLarge
  have hLargeGen : Λgen ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hLarge
  have hLargeW : W ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hLarge
  have hScale : 1 ≤ x := hΛgen.trans hLargeGen
  have hx : 0 < x := zero_lt_one.trans_le hScale
  have hM : 1 ≤ M := Real.one_le_rpow hScale (by norm_num)
  have hMcut : M ≤ 1 * x ^ (5 / 9 : ℝ) := by simp only [M, x, one_mul, le_rfl]
  have hab : a < b := mul_lt_mul_of_pos_left (sub_lt_sub_right hHit.1 _) (sq_pos_of_pos hx)
  have ha : clock a = r := physicalTime_normalizedTime hx.ne' origin r
  have hb : clock b = qPhys := physicalTime_normalizedTime hx.ne' origin qPhys
  have hTime : MapsTo clock J (Ico 0 T) := fun t ht =>
    ⟨hr.1.trans (ha.symm.trans_le (physicalTime_monotone scale origin ht.1)),
      ((physicalTime_monotone scale origin ht.2).trans_eq hb).trans_lt (hHit.2.trans hs)⟩
  have hOSeed : O ⊆ seeds := by
    have hRootSeed : Λseed ≤ root := (le_max_right _ _).trans hRoot
    exact ((hAnnulus root hRootSeed).1 O
      (fun n hn => ⟨hρ.trans (hOBand n hn).1, (hOBand n hn).2.trans hCap⟩)).trans hBorn
  have hFloor (n : WaveVector) (hn : n ∈ O) : Olo * x ≤ frequencyMagnitude n := by
    calc
      _ ≤ Olo * (ratio * root) := mul_le_mul_of_nonneg_left hCompare hOlo.le
      _ = lo * root := by dsimp only [Olo]; field_simp [hRatio.ne']
      _ ≤ ρ := hρ
      _ ≤ _ := (hOBand n hn).1
  let corner (t : ℝ) : Space := fun i => center t i - 1 / 2
  obtain ⟨hχ, hχc, hCell₀, _⟩ := hCut x hLargeW
  have hCell (t : ℝ) (ht : t ∈ J) : tsupport χ ⊆ affinePosition x (center t) (F t) ⁻¹'
      {y : Space | ∀ i, y i ∈ Ioc (corner t i) (corner t i + 1)} :=
    hCell₀ F center (fun t ht => (hFrame t ht).1) t ht
  let χV : V → ℝ := χ ∘ chart
  have hχS : (fun x : Space => χV (chart.symm x)) = χ := by
    funext y
    exact congrArg χ (chart.apply_symm_apply y)
  have hχVbound (y : V) : χV y ∈ Icc (0 : ℝ) 1 := hχBound ((x / W)⁻¹ • chart y)
  have hχV₁ (y : V) : |χV y| ≤ 1 := (abs_of_nonneg (hχVbound y).1).trans_le (hχVbound y).2
  have hχV₂ (y : V) : |1 - χV y| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hχVbound y).2)]
    exact sub_le_self _ (hχVbound y).1
  have hχPlateau (y : Space) (hy : ‖y‖ < β * x) : χV (chart.symm y) = 1 := by
    have hRadius : 0 < x / W := div_pos hx hWpos
    have hNorm : ‖y‖ ≤ x / W := by
      simpa only [β, div_eq_mul_inv, mul_comm] using hy.le
    rw [show χV (chart.symm y) = χ y from congrFun hχS y]
    exact scaledCutoff_eq_one_of_norm_le hχOne hRadius hNorm
  have hCellV (t : ℝ) (ht : t ∈ J) :
      tsupport (fun y : Space => χV (chart.symm y)) ⊆ affinePosition x (center t) (F t) ⁻¹'
        {y : Space | ∀ i, y i ∈ Ioc (corner t i) (corner t i + 1)} := by
    rw [hχS]
    exact hCell t ht
  have hFrameData := @SolvesOn.periodicLowFrequencyChart_frame_regularity T ν origin M a b u₀ u p
    hu hν.le hM hab.le scale center F hTime hChart
  have hCenter : ContinuousOn center J := fun t ht => (hChart t ht).1.continuousWithinAt
  let ζ : V → ℝ := scaledCutoff (x / Wdrift) ζ₀ ∘ chart
  let Dζ : Space →L[ℝ] Space := (x / Wdrift)⁻¹ • ContinuousLinearMap.id ℝ Space
  have hζ : ContDiff ℝ ∞ ζ := (hζ₀.comp Dζ.contDiff).comp chart.contDiff
  have hζc : HasCompactSupport ζ :=
    (hasCompactSupport_scaledCutoff hζ₀c (div_pos hx hWd)).comp_homeomorph chart.toHomeomorph
  have hActualGen := hGenerator scale hLargeGen M hM hMcut a b hab.le origin center F hTime hChart hFrame hζ hζc
  obtain ⟨A, Dop, _, _, _, _, hA, _, _, hDop, hFormula, hAdj⟩ := hActualGen
  have hActualSelect := hSelectData (ret := ret) (active := active) hSeed hActive hs hHit hHitT hPrefix scale
    hLargeSelect hCompare origin O hOSeed hO (fun n hn => ⟨hFloor n hn, (hOBand n hn).2⟩)
    χV (hχ.continuous.comp chart.continuous) hχV₁ hχV₂ (hχc.comp_homeomorph chart.toHomeomorph)
    hχPlateau center F hCenter hFrameData.2.1 hDet hFrame hCellV H hH hCenters hInput hEvent A hAdj
  obtain ⟨_, _, _, hClockPrefix, φ, z, U, hφBand, hφ, hzb, hz, hzW, hDecay, _, hU, _, hGuard, hEnd,
    q, hq, hqPhys, hLowerHit, _, hLength, _⟩ := hActualSelect
  let Lerp := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  have hzBand (t : ℝ) (ht : t ∈ J) : z t ∈ packetFourierBand K :=
    (mem_annularEuclideanSolenoidalBand.mp (hzW t ht)).1
  have hFix (t : ℝ) (ht : t ∈ J) : Lerp (z t) = z t := (mem_annularEuclideanSolenoidalBand.mp (hzW t ht)).2
  have hB : b ∈ J := ⟨hab.le, le_rfl⟩
  have hEnd' : upper ≤ |⟪U b, Lerp (z b)⟫_ℝ| := by rw [hFix b hB, hzb]; exact hEnd
  have hLower' : |⟪U q, Lerp (z q)⟫_ℝ| = lower := by
    rw [hFix q (Ioo_subset_Icc_self hq)]
    exact hLowerHit
  have hU' (t : ℝ) (ht : t ∈ J) : ∀ᵐ y ∂vol, U t y =
      complexAffineVelocity (χ (chart y) • affineOneForm clock center (parabolicFrame (fun _ => scale) F)
        (periodicTerminalAnnularForward O u) (chart y, t)) := by
    filter_upwards [hU t ht] with y hy
    rw [hy, parabolicOneForm_eq] <;> rfl
  have hPayOrHigh := hCharge (ret := ret) (active := active) hSeed hActive hr hs hBorn
    ((le_max_left _ _).trans hRoot) hHit hPrefix scale hLargeCharge hCompare hCap
    (a := a) (b := b) (q := q) (origin := origin) (ρ := ρ) hq hLength.le hρ
    O hO hOBand F center corner cell hClockPrefix hChart hDet hFrame hCell hGuard hζ hζc
    A Dop z U φ hA hz hzBand hU' hφ hDecay hEnd' hLower' hDop (fun t _ => hFormula t (z t))
  refine ⟨hCell, q, hq, hqPhys, ?_⟩
  rcases hPayOrHigh with hPaid | ⟨Ψ, hΨ, hRep, hHigh⟩
  · left
    change pay * x⁻¹ ≤ (dissipationMeasure T ν cell u (Ioc (clock q) (clock b))).toReal at hPaid
    rw [hb] at hPaid
    exact hPaid
  · right
    have hDecayNorm := @affineDualMetric_decay_norm_uniform a b κ E hE F z φ hφ hB hFrame hDecay
    refine ⟨z, Ψ, (fun t ht => ⟨hzBand t ht, ?_⟩), hΨ, hRep, hHigh⟩
    have hExp : Real.exp (-κ * (b - t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (sub_nonneg.mpr ht.2))
    exact (hDecayNorm.2 t ht).trans (mul_le_of_le_one_right (by positivity) hExp)

#print axioms SolvesOn.exists_registered_plateau_payment_or_ownedHighSource

end NavierStokes
