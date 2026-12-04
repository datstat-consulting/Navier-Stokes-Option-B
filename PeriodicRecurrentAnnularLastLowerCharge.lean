import PeriodicRecordedAffineAnnularAdjointWorkBalance
import PeriodicRecordedAffineAnnularThreeWorkCharge
import PeriodicRecurrentAnnularAdjointLowDebit
import PeriodicAffineHeatFloorMetricCoefficients
import AffineMetricLeakageScaleAbsorption
import AffineEuclideanLerayOrthogonal

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "chart" => (EuclideanSpace.equiv (Fin 3) ℝ)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ _
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
/-- The same seeded prefix that gives the projected cutoff state pays its
    low commutator. At sufficiently large scale the last-lower test then
    yields either the inverse-scale shell debit or an actual owned high hit. -/
theorem SolvesOn.exists_annular_lastLower_charge_of_seededPrefix
    {K : Set V} (hK : IsCompact K) {T ν Rseed lo hi ratio R₀ Eframe κ width terminal lower upper Ucap zcap R K₀ rout Csource : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hlo : 0 < lo) (hhi : hi < 768 * Rseed) (hRatio : 0 < ratio) (hR₀ : 0 ≤ R₀)
    (hE : 0 ≤ Eframe) (hκ : 0 ≤ κ) (hWidth : 0 ≤ width) (hTerminal : 0 ≤ terminal)
    (hGap : lower < upper) (hUcap : 0 ≤ Ucap) (hzcap : 0 ≤ zcap)
    (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀) (hrout : 0 ≤ rout) (hball : K ⊆ Metric.closedBall (0 : V) rout)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall (0 : V) R)
    (hCsrc : 0 ≤ Csource) (hsourceBound : CutoffAdjointHighSourceBound K Eframe χ Csource)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    let d := (upper - lower) / 4
    let Btest := zcap ^ 2 * width
    ∃ Λroot ≥ (1 : ℝ), ∃ Λscale ≥ (1 : ℝ), ∃ Cp ≥ (0 : ℝ), ∃ Cv ≥ (0 : ℝ),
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
      ∀ {a b q origin ρ bound : ℝ}, q ∈ Ioo a b → b - q ≤ width → lo * root ≤ ρ →
        0 < bound → Csource * Btest ≤ bound ^ 2 →
      ∀ (O : Finset WaveVector), (∀ n, -n ∈ O ↔ n ∈ O) →
        (∀ n ∈ O, ρ ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ R₀ * (scale : ℝ)) →
      ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space),
        let J := Icc a b
        let clock := physicalTime scale origin
        let M := (scale : ℝ) ^ (5 / 9 : ℝ)
        let par := parabolicFrame (fun _ => scale) F
        let χS (x : Space) := χ ((chart).symm x)
        let W := affineOneForm clock center par (periodicTerminalAnnularForward O u)
        let Vcut (y : V) (t : ℝ) := χ y • W (chart y, t)
        MapsTo clock J (Icc r hitPhys) →
        SolvesAffineChartOn
          (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
          ((scale : ℝ)⁻¹ ^ 2) center F J →
        (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
        (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ Eframe ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ Eframe) →
        (∀ t ∈ J, tsupport χS ⊆ affinePosition scale (center t) (F t) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
      ∀ (A Dop : ℝ → Packet →L[ℝ] Packet) (z Ubase : ℝ → Packet) (φ : Packet),
        let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        let w (t : ℝ) := L (z t)
        ContinuousOn A J →
        (∀ t ∈ J, HasDerivWithinAt z ((A t).adjoint (z t)) J t) →
        (∀ t ∈ J, z t ∈ packetFourierBand K) →
        (∀ t ∈ J, ‖z t‖ ≤ zcap) →
        (∀ t ∈ J, ∀ᵐ y ∂vol, Ubase t y = complexAffineVelocity (Vcut y t)) →
        (∀ t ∈ J, ‖Ubase t‖ ≤ Ucap) →
        ‖φ‖ ≤ 1 →
        (∀ t ∈ J, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
          Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        upper ≤ |⟪Ubase b, w b⟫_ℝ| → |⟪Ubase q, w q⟫_ℝ| = lower →
        (∀ t ∈ J, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
          (𝓕 (Dop t v) : Packet) ξ =
            ((ν * (-affineMetricDiffusionSymbol (affineEuclideanFrame (F t)) ξ) : ℝ) : ℂ) •
              (𝓕 v : Packet) ξ) →
        (letI : CompleteSpace (packetFourierBand K) :=
            (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
          let P := (packetFourierBand K).starProjection
          let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
          let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
            (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp
              (F t).toContinuousLinearMap)
          let D (t : ℝ) := affineCompactBandDrift hK C
            (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t) (fun x => u (x, clock t)))
          ∀ t ∈ J, (A t).adjoint (z t) = Dop t (z t) + P (L
            (-(G t).adjoint ((S t).adjoint (L (P (z t)))) +
              (G t).adjoint ((D t).adjoint (L (P (z t))))))) →
        ((min (ν * (d / 2) / (1 + Real.sqrt (360 * (Cp * zcap ^ 2))))
          (ν * (d / 2) ^ 2 / ((b - q) * (1 + 3 * (Cv * zcap ^ 2))))) * (scale : ℝ)⁻¹ ≤
            (dissipationMeasure T ν cell u (Ioc (clock q) (clock b))).toReal) ∨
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
                (fun x => χS x • complexPacketRealVelocity (Ψ ((chart).symm x, t)))
                {n | M < frequencyMagnitude n} (g₀ t) := by
  intro d Btest
  have hd : 0 < d := div_pos (sub_pos.mpr hGap) (by norm_num)
  have hδ : 0 < d / 2 := div_pos hd (by norm_num)
  obtain ⟨Λroot, hΛroot, Λlow, hΛlow, hLow⟩ :=
    hu.exists_abs_terminalAnnularCutoffLowError_work_lt_of_seededPrefix
      (κ := κ) (width := width) hν.le hlo hhi hRatio hR₀ hE hκ hδ hTerminal χ hχ.continuous hc hχ₁
  obtain ⟨G₀, hG₀, S₀, hS₀, T₀, hT₀, M₀, hM₀, B₀, hB₀, hCoefficients⟩ :=
    hu.exists_periodicAffine_heatFloor_metric_coefficients (D := 1)
      hν.le hE zero_le_one hR hK₀ χ hχ hc hχ₁ hχ' hsupp hK C
  obtain ⟨Λmetric, hΛmetric, hMetric⟩ :=
    exists_affineMetricLeakageFamilyTrace_small_above_scale (ι := Unit) hK C hC
      hG₀ hS₀ hT₀ hM₀ hB₀ hUcap hzcap hWidth hδ
  obtain ⟨Cp, hCp, Cv, hCv, hCharge⟩ :=
    hu.annularAffine_threeWork_charge_of_lastLower (cutCap := 1)
      hK hν hmean hE zero_le_one hR hK₀ hrout hball χ hχ hc hχ₁ hχ' hsupp hCsrc hsourceBound
  refine ⟨Λroot, hΛroot, max Λlow Λmetric, hΛlow.trans (le_max_left _ _), Cp, hCp, Cv, hCv, ?_⟩
  intro r s root B floor charge detector testConstant aboveTestConstant ledger payment seeds original regs basePoint
    ret active hSeed hActive hr hs hBorn hRoot hitPhys hHit hPrefix scale hLarge hCompare hUpper
    a b q origin ρ bound hq hShort hρ hbound hBtest O hO hOBand F center corner cell J clock M par χS W Vcut
    hClockPrefix hChart hDet hFrame hCell A Dop z Ubase φ L w hA hz hBand hCap hUbase hBaseCap hφ hDecay
    hEnd hCross hDop hFormula
  have hl : Λlow ≤ (scale : ℝ) := (le_max_left _ _).trans hLarge
  have hm : Λmetric ≤ (scale : ℝ) := (le_max_right _ _).trans hLarge
  have hScale : 1 ≤ (scale : ℝ) := hΛlow.trans hl
  have hM : 1 ≤ M := Real.one_le_rpow hScale (by norm_num)
  have hMcut : M ≤ 1 * (scale : ℝ) ^ (5 / 9 : ℝ) := by simp only [M, one_mul, le_rfl]
  have hab : a < b := hq.1.trans hq.2
  have hSub : Icc q b ⊆ J := Icc_subset_Icc_left hq.1.le
  have hClock : MapsTo clock J (Ico 0 T) := fun t ht =>
    ⟨hr.1.trans (hClockPrefix ht).1, (hClockPrefix ht).2.trans_lt (hHit.2.trans hs)⟩
  obtain ⟨_, hF, hFinv, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν.le hM hab.le scale center F hClock hChart
  have hCenter : ContinuousOn center J := fun t ht => (hChart t ht).1.continuousWithinAt
  have hCoef (t : ℝ) (ht : t ∈ J) := hCoefficients (clock t) (hClock ht) scale hScale M hM hMcut
    (F t) (hFrame t ht).1 (hFrame t ht).2 (center t)
  let Dcap := M₀ * (scale : ℝ) ^ (-(19 / 18 : ℝ))
  let Ecap := B₀ * (scale : ℝ) ^ (-(19 / 18 : ℝ))
  have hDcap : 0 ≤ Dcap := mul_nonneg hM₀ (Real.rpow_nonneg (zero_le_one.trans hScale) _)
  have hEcap : 0 ≤ Ecap := mul_nonneg hB₀ (Real.rpow_nonneg (zero_le_one.trans hScale) _)
  obtain ⟨U, Ψ, sz, _, hΨ, hU, hRep, hsz, hHighC, hShellC, _, hLeakC, _, hWork⟩ :=
    hu.exists_periodicTerminalAnnular_cutoff_adjoint_work_balance hK hν hM hab scale O F center hClock
      hChart χ hχ hc A hA z hz hBand C hC hDcap hEcap
      (fun t ht => (hCoef t ht).2.2.2.1) (fun t ht => (hCoef t ht).2.2.2.2) Dop hDop hFormula
  have hUeq (t : ℝ) (ht : t ∈ J) : U t = Ubase t := by
    apply Lp.ext
    filter_upwards [hU t ht, hUbase t ht] with y hy hz
    exact hy.trans (by simpa only [χS, (chart).symm_apply_apply] using hz.symm)
  have hUbound (t : ℝ) (ht : t ∈ J) : ‖U t‖ ≤ Ucap * Real.sqrt (scale : ℝ) := by
    rw [hUeq t ht]
    exact (hBaseCap t ht).trans (le_mul_of_one_le_right hUcap (Real.one_le_sqrt.mpr hScale))
  have hwCap (t : ℝ) (ht : t ∈ J) : ‖w t‖ ≤ zcap := by
    have hL : ‖L (z t)‖ ≤ 1 * ‖z t‖ := L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z t)
    exact (by simpa only [w, one_mul] using hL : ‖w t‖ ≤ ‖z t‖).trans (hCap t ht)
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
  let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
    (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp
      (F t).toContinuousLinearMap)
  let ρc (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t) (fun x => u (x, clock t))
  let D (t : ℝ) := affineCompactBandDrift hK C (ρc t)
  let leak := affineMetricLeakageFamilyTrace P C G S D U sz (fun (_ : Unit) => w) ρc ()
  let low (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))
  have hLeakSmall : |∫ t in q..b, leak t| < d / 2 :=
    hMetric (scale : ℝ) hm q b hq.2.le hShort G S D U sz (fun (_ : Unit) => w) ρc
      (fun t ht => (hCoef t (hSub ht)).1) (fun t ht => (hCoef t (hSub ht)).2.1)
      (fun t ht => (hCoef t (hSub ht)).2.2.1) (fun t ht => (hCoef t (hSub ht)).2.2.2.1)
      (fun t ht => (hCoef t (hSub ht)).2.2.2.2) (fun t ht => hUbound t (hSub ht))
      (fun t ht => hsz t (hSub ht))
      (fun _ t ht => ⟨affinePhysicalLeray_mem_packetFourierBand _ K (hBand t (hSub ht)), hwCap t (hSub ht)⟩)
      (fun _ => hLeakC.mono hSub) ()
  have hLowSmall : |∫ t in q..b, low t| < d / 2 := by
    have h := hLow hSeed hActive hr hs hBorn hRoot hHit hPrefix scale hl hCompare hUpper
      hq.2.le hShort hρ O hO hOBand F center (fun _ ht => hClockPrefix (hSub ht))
      (fun t ht => hDet t (hSub ht)) (fun t ht => hFrame t (hSub ht)) z φ hφ
      (fun t ht => hDecay t (hSub ht)) Ψ (hΨ.mono fun _ ht => ⟨ht.1, hSub ht.2⟩)
      (fun t ht => hRep t (hSub ht))
    exact h.2.2
  have hbw : b ∈ J := ⟨hab.le, le_rfl⟩
  have hqw : q ∈ J := ⟨hq.1.le, hq.2.le⟩
  have hwCont : ContinuousOn w J := L.continuous.comp_continuousOn fun t ht => (hz t ht).continuousWithinAt
  have hwi : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume q b :=
    ((hwCont.mono hSub).norm.pow 2).intervalIntegrable_of_Icc hq.2.le
  have hWB : (∫ t in q..b, ‖w t‖ ^ 2) ≤ Btest := by
    calc
      _ ≤ ∫ _ in q..b, zcap ^ 2 := intervalIntegral.integral_mono_on hq.2.le hwi intervalIntegrable_const
        (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hwCap t (hSub ht)) 2)
      _ = zcap ^ 2 * (b - q) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hShort (sq_nonneg _)
  have hSmall : |∫ t in q..b, leak t| + |∫ t in q..b, low t| < d := by
    linarith only [hLeakSmall, hLowSmall]
  have hBalance := hWork q hqw
  have hDebit := hCharge scale hScale hq hGap hM hMcut (show M ≤ M from le_rfl) hzcap hbound hBtest O hO
    F center corner z Ψ cell hF hFinv hCenter hClock hΨ hBand hCap hRep hDet hFrame hCell
    (hShellC.mono hSub) hwi hWB
    (show upper ≤ |⟪U b, w b⟫_ℝ| from by rwa [hUeq b hbw])
    (show |⟪U q, w q⟫_ℝ| = lower from by rwa [hUeq q hqw])
    hBalance hSmall
  rcases hDebit with hPay | hOwned
  · exact Or.inl hPay
  · exact Or.inr ⟨Ψ, hΨ, hRep, hOwned⟩

#print axioms SolvesOn.exists_annular_lastLower_charge_of_seededPrefix

end NavierStokes
