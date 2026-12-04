import PeriodicAnnularRawHighRatioPayment
import PeriodicAffineAnnularReceiverMass
import PeriodicAffineOwnedReceiverEnergyCap
import PeriodicAffineRetainedSignalContinuity
import PeriodicAffinePhysicalWorkIntervalTimeChange
import PeriodicAffineOwnedThreeWorkWindow
import PeriodicRecordedAffineAnnularOwnedHighSource

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "chart" => (EuclideanSpace.equiv (Fin 3) ℝ)
local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7300000 in
/-- At the first hit of the actual annular cutoff source, either the same
    physical interval pays a fixed amount or the signed work keeps half
    its charge with both inputs below the power cutoff. The output gate
    and original first-input floor are retained in either branch. -/
theorem SolvesOn.owned_annularHigh_physicalPayment_or_powerCutoff_charge_with_source_prefix
    {K : Set V} (hK : IsCompact K) {T ν origin q b M bound δ B C Ef amp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hδ : 0 < δ)
    (hB : 1 ≤ B) (hC : 2 * B ≤ C) (hEf : 0 ≤ Ef) (hAmp : 0 ≤ amp)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hM : M ≤ (scale : ℝ))
    (O : Finset WaveVector) (hO₀ : (0 : WaveVector) ∉ O)
    (hO : ∀ n ∈ O, frequencyMagnitude n ≤ B * (scale : ℝ))
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχb : ∀ y, |χ y| ≤ 1)
    (z : ℝ → Packet) (Φ : V × ℝ → C³)
    (high : ℝ → ℝ) (g g₀ : ℝ → PhysicalPeriodicSource)
    (hHit : OwnedHighConvectionSourceHitData hu scale origin q b M bound δ high g)
    (hg : g = physicalAnnularOutputProjection O ∘ g₀) :
    let aScale := (scale : ℝ)
    let clock := physicalTime aScale origin
    let I := Icc q b
    let θ (t : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ ((chart).symm y, t))
    let G (t : ℝ) := affineHighOutputReceiver aScale (e t) (center t) (θ t)
    MapsTo clock I (Ico 0 T) →
    ContinuousOn (fun t => (e t).toContinuousLinearMap) I → ContinuousOn center I →
    (∀ t ∈ I, ‖(e t).toContinuousLinearMap‖ ≤ Ef) →
    (∀ t ∈ I, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ I, tsupport χ ⊆ affinePosition aScale (center t) (e t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    (∀ t ∈ I, z t ∈ packetFourierBand K) → ContinuousOn Φ (univ ×ˢ I) →
    (∀ t ∈ I, (fun y => Φ (y, t)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    (∀ t ∈ I, ‖z t‖ ≤ amp) →
    (∀ t ∈ I, AffineHighDerivativeSourceBundle aScale (e t) (center t) (θ t)
      {n | M < frequencyMagnitude n} (g₀ t)) →
    ∃ t ∈ Ioo q b,
      ∃ k : ℝ, 1 ≤ k ∧
      let source := normalizedFourierSourceAt hu zero_lt_one 0
      let sourceTest (x : ℝ) := k • ((((aScale : ℝ) : ℂ) ^ 2) • g (normalizedTime aScale origin x))
      (∃ hG : MemLp sourceTest 2 (ownershipTimeMeasure (clock q) (clock t)), ‖hG.toLp sourceTest‖ = bound) ∧
      (∀ x ∈ Ioc (clock q) (clock t), ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < M →
        physicalPeriodicSourceBasis.repr (sourceTest x) m = 0) ∧
      |∫ x in Ioc (clock q) (clock t), (⟪sourceTest x, source x⟫_ℂ).re| = k * δ ∧
      (∀ v ∈ Ico q t, |∫ x in Ioc (clock q) (clock v), (⟪sourceTest x, source x⟫_ℂ).re| < k * δ) ∧
      let R := (C * Real.sqrt aScale) * aScale
      let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
      let first (τ : ℝ) (n : WaveVector) := if M < frequencyMagnitude n then c τ n else 0
      let low (τ : ℝ) := -(periodicBandPairing O (G τ)
        (fullConvection (lowInputModes R (first τ)) (lowInputModes R (c τ)))).re
      let K₁ := Real.sqrt ((5 * B) ^ 3) * (1 + (Real.sqrt 3 * (Ef * ‖complexPacketRealVelocity‖)) * amp)
      (ν * δ * C ^ 2 / (72 * B * K₁)) ≤ (dissipationMeasure T ν cell u (Ioc (clock q) (clock t))).toReal ∨
        IntegrableOn low (Ioc q t) ∧ ∃ sign : ℝ, |sign| = 1 ∧
          sign * (∫ τ in q..t, high τ) = δ ∧ δ / 2 ≤ sign * (∫ τ in Ioc q t, low τ) := by
  intro aScale clock I θ G hClock he hCenter hFrame hDet hCell hz hΦ hRep hNorm hG₀
  obtain ⟨t, ht, k, hk, hG, hSupport, hCharge, hBefore⟩ := hHit.exists_normalized_prefix
  have hq : q ∈ I := ⟨le_rfl, ht.1.le.trans ht.2.le⟩
  have hti : t ∈ I := ⟨ht.1.le, ht.2.le⟩
  refine ⟨t, ht, k, hk, hG, hSupport, hCharge, hBefore, ?_⟩
  dsimp only
  let R := (C * Real.sqrt aScale) * aScale
  let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
  let first (τ : ℝ) (n : WaveVector) := if M < frequencyMagnitude n then c τ n else 0
  let full (τ : ℝ) := (periodicBandPairing O (G τ) (fullConvection (first τ) (c τ))).re
  let low (τ : ℝ) := (periodicBandPairing O (G τ)
    (fullConvection (lowInputModes R (first τ)) (lowInputModes R (c τ)))).re
  let A := Real.sqrt 3 * (Ef * ‖complexPacketRealVelocity‖)
  let mass := 1 + A * amp
  let K₁ := Real.sqrt ((5 * B) ^ 3) * mass
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hMassPos : 0 < mass := by dsimp only [mass]; positivity
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  have hScalePos : 0 < aScale := zero_lt_one.trans_le hscale
  have hFloor : 2 * M ≤ R := by
    have hBigC : 2 ≤ C := (by linarith only [hB] : 2 ≤ 2 * B).trans hC
    have hBigRatio : 2 ≤ C * Real.sqrt aScale := hBigC.trans
      (le_mul_of_one_le_right (zero_le_two.trans hBigC) (Real.one_le_sqrt.mpr hscale))
    exact (mul_le_mul_of_nonneg_left hM (by norm_num : 0 ≤ (2 : ℝ))).trans
      (mul_le_mul_of_nonneg_right hBigRatio hScalePos.le)
  have hClockLe : clock q ≤ clock t := physicalTime_monotone _ _ ht.1.le
  have hθ (τ : ℝ) (hτ : τ ∈ I) : ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ) :=
    ⟨hχ.smul ((contDiff_projectedCutoffAdjointSlice hK z hz Φ hΦ hRep hτ).of_le (by simp)), hχc.smul_right⟩
  have hθsupp (τ : ℝ) : tsupport (θ τ) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro y hy
    by_contra hOut
    exact hy (by simp [θ, image_eq_zero_of_notMem_tsupport hOut])
  have hθC : ContinuousOn (fun v : ℝ × Space => θ v.1 v.2) (I ×ˢ univ) := by
    have hΦ' := hΦ.comp (((chart).symm.continuous.comp continuous_snd).prodMk continuous_fst).continuousOn
      (fun v (hv : v ∈ I ×ˢ (univ : Set Space)) => ⟨mem_univ _, hv.1⟩)
    exact (hχ.continuous.comp continuous_snd).continuousOn.smul
      (complexPacketRealVelocity.continuous.comp_continuousOn hΦ')
  have hGC (n : WaveVector) : ContinuousOn (fun τ => G τ n) I :=
    continuousOn_affineHighOutputReceiver_of_compact_support aScale e he center hCenter θ (tsupport χ) hχc hθC
      (fun τ _ y hy => by simp [θ, image_eq_zero_of_notMem_tsupport hy]) n
  have hCap (τ : ℝ) (hτ : τ ∈ I) : (∑ n ∈ O, ‖G τ n‖) ≤ K₁ := by
    have hSlice : Continuous (fun y => Φ (y, τ)) :=
      continuousOn_univ.mp (hΦ.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨mem_univ _, hτ⟩))
    have hMass := sqrt_sum_sq_cutoffProjectedAdjoint_chart_le hχ.continuous hχc zero_le_one hχb hEf
      (e τ) (hFrame τ hτ) (z τ) (fun y => Φ (y, τ)) hSlice (hRep τ hτ)
    have hRead : Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ A * ‖z τ‖ := by
      simpa only [A, mul_one] using hMass
    have hSqu : Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ mass :=
      hRead.trans ((mul_le_mul_of_nonneg_left (hNorm τ hτ) hA).trans (le_add_of_nonneg_left zero_le_one))
    have hEnergy := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqu 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)] at hEnergy
    exact sum_norm_affineHighOutputReceiver_le_of_annularChartEnergy (scale := aScale) (A := mass)
      hscale hB hMassPos.le O hO₀ hO (e τ) (hDet τ hτ)
      (center τ) (corner τ) (θ := θ τ) (hθ τ hτ).1.continuous ((hθsupp τ).trans (hCell τ hτ)) hEnergy
  let Src := normalizedFourierSourceAt hu zero_lt_one 0
  have hSigned (τ : ℝ) (hτ : τ ∈ I) : -full τ = (⟪g τ, Src (clock τ)⟫_ℂ).re := by
    let gate (n : WaveVector) : ℝ := if n ∈ O then 1 else 0
    have hGate (n : WaveVector) : gate n ∈ Icc (0 : ℝ) 1 := by by_cases hn : n ∈ O <;> simp [gate, hn]
    have hWeight (n : WaveVector) (hn : n ∉ O) : gate n = 0 := if_neg hn
    have hProjection : physicalSourceOutputRealMultiplier gate hGate = physicalAnnularOutputProjection O := rfl
    have hPair := hu.inner_outputGate_affineHighSource_eq_bandPairing (hClock hτ)
      ((hu.velocityFourierCoeff_zero_eq_initial hν (hClock hτ)).trans hmean)
      (hθ τ hτ).1 (hθ τ hτ).2 (hG₀ τ hτ) O gate hGate hWeight
    change ⟪physicalSourceOutputRealMultiplier gate hGate (g₀ τ), Src (clock τ)⟫_ℂ =
      -periodicBandPairing O (fun n => (gate n : ℂ) • G τ n) (fullConvection (first τ) (c τ)) at hPair
    have hEq : periodicBandPairing O (fun n => (gate n : ℂ) • G τ n) (fullConvection (first τ) (c τ)) =
        periodicBandPairing O (G τ) (fullConvection (first τ) (c τ)) := by
      unfold periodicBandPairing
      exact Finset.sum_congr rfl fun n hn => by simp only [gate, if_pos hn, Complex.ofReal_one, one_smul]
    rw [hProjection, hEq] at hPair
    simpa only [hg, Function.comp_apply, Complex.neg_re, full] using (congrArg Complex.re hPair).symm
  have hTimeWork := integral_physicalTime_source_eq_work_on_interval scale hscale hq hti ht.1.le
    (fun τ => -full τ) g Src hSigned
  have hWork : (∫ τ in q..t, high τ) = -(∫ τ in Ioc q t, full τ) := by
    rw [← hHit.1 t hti, intervalIntegral.integral_of_le hClockLe]
    exact hTimeWork.trans (integral_neg _)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hScalePair (x : ℝ) :
      (⟪k • ((((aScale : ℝ) : ℂ) ^ 2) • g (normalizedTime aScale origin x)), Src x⟫_ℂ).re =
        k * (⟪(((aScale : ℝ) : ℂ) ^ 2) • g (normalizedTime aScale origin x), Src x⟫_ℂ).re := by
    let W : PhysicalPeriodicSource := (((aScale : ℝ) : ℂ) ^ 2) • g (normalizedTime aScale origin x)
    change (⟪k • W, Src x⟫_ℂ).re = k * (⟪W, Src x⟫_ℂ).re
    change (⟪(k : ℂ) • W, Src x⟫_ℂ).re = k * (⟪W, Src x⟫_ℂ).re
    simp only [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hFullCharge : |∫ τ in Ioc q t, full τ| = δ := by
    change |∫ x in Ioc (clock q) (clock t),
      (⟪k • ((((aScale : ℝ) : ℂ) ^ 2) • g (normalizedTime aScale origin x)), Src x⟫_ℂ).re| = k * δ at hCharge
    simp_rw [hScalePair] at hCharge
    rw [integral_const_mul, hTimeWork, integral_neg, abs_mul, abs_of_nonneg hk₀.le, abs_neg] at hCharge
    exact mul_left_cancel₀ hk₀.ne' hCharge
  have hInv (τ : ℝ) : normalizedTime aScale origin (clock τ) = τ := by
    dsimp only [clock, normalizedTime, physicalTime]
    field_simp [hScalePos.ne']
    ring
  have hIcc : Icc (normalizedTime aScale origin (clock q)) (normalizedTime aScale origin (clock t)) ⊆ I := by
    rw [hInv, hInv]
    exact Icc_subset_Icc_right ht.2.le
  have hq' : normalizedTime (scale : ℝ) origin (clock q) = q := hInv q
  have ht' : normalizedTime (scale : ℝ) origin (clock t) = t := hInv t
  have hLocal := hu.rawAnnularHighFirst_payment_or_powerCutoff_charge hν hscale
    (zero_lt_one.trans_le hB) hK₁ hC (hClock hq).1 hClockLe (hClock hti).2 cell O hO hFloor G
    (fun n _ => (hGC n).mono hIcc) (fun τ hτ => hCap τ (hIcc hτ)) (d := δ) hδ (by
      dsimp only
      rw [hq', ht']
      exact hFullCharge.ge)
  dsimp only at hLocal
  rw [hq', ht'] at hLocal
  rcases hLocal with hPaid | ⟨hLowInt, sign, hSign, hOrient, hRetain⟩
  · exact Or.inl hPaid
  · right
    refine ⟨hLowInt.neg, -sign, by simpa only [abs_neg] using hSign, ?_, ?_⟩
    · rw [hWork, neg_mul_neg]
      exact hOrient.trans hFullCharge
    · rw [integral_neg, neg_mul_neg]
      exact hRetain

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Read the payment or the signed power-cutoff charge on the prefix
    selected by the original annular source. -/
theorem SolvesOn.owned_annularHigh_physicalPayment_or_powerCutoff_charge
    {K : Set V} (hK : IsCompact K) {T ν origin q b M bound δ B C Ef amp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hδ : 0 < δ)
    (hB : 1 ≤ B) (hC : 2 * B ≤ C) (hEf : 0 ≤ Ef) (hAmp : 0 ≤ amp)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hM : M ≤ (scale : ℝ))
    (O : Finset WaveVector) (hO₀ : (0 : WaveVector) ∉ O)
    (hO : ∀ n ∈ O, frequencyMagnitude n ≤ B * (scale : ℝ))
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχb : ∀ y, |χ y| ≤ 1)
    (z : ℝ → Packet) (Φ : V × ℝ → C³)
    (high : ℝ → ℝ) (g g₀ : ℝ → PhysicalPeriodicSource)
    (hHit : OwnedHighConvectionSourceHitData hu scale origin q b M bound δ high g)
    (hg : g = physicalAnnularOutputProjection O ∘ g₀) :
    let aScale := (scale : ℝ)
    let clock := physicalTime aScale origin
    let I := Icc q b
    let θ (t : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ ((chart).symm y, t))
    let G (t : ℝ) := affineHighOutputReceiver aScale (e t) (center t) (θ t)
    MapsTo clock I (Ico 0 T) →
    ContinuousOn (fun t => (e t).toContinuousLinearMap) I → ContinuousOn center I →
    (∀ t ∈ I, ‖(e t).toContinuousLinearMap‖ ≤ Ef) →
    (∀ t ∈ I, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ I, tsupport χ ⊆ affinePosition aScale (center t) (e t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    (∀ t ∈ I, z t ∈ packetFourierBand K) → ContinuousOn Φ (univ ×ˢ I) →
    (∀ t ∈ I, (fun y => Φ (y, t)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    (∀ t ∈ I, ‖z t‖ ≤ amp) →
    (∀ t ∈ I, AffineHighDerivativeSourceBundle aScale (e t) (center t) (θ t)
      {n | M < frequencyMagnitude n} (g₀ t)) →
    ∃ t ∈ Ioo q b,
      let R := (C * Real.sqrt aScale) * aScale
      let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
      let first (τ : ℝ) (n : WaveVector) := if M < frequencyMagnitude n then c τ n else 0
      let low (τ : ℝ) := -(periodicBandPairing O (G τ)
        (fullConvection (lowInputModes R (first τ)) (lowInputModes R (c τ)))).re
      let K₁ := Real.sqrt ((5 * B) ^ 3) * (1 + (Real.sqrt 3 * (Ef * ‖complexPacketRealVelocity‖)) * amp)
      (ν * δ * C ^ 2 / (72 * B * K₁)) ≤ (dissipationMeasure T ν cell u (Ioc (clock q) (clock t))).toReal ∨
        IntegrableOn low (Ioc q t) ∧ ∃ sign : ℝ, |sign| = 1 ∧
          sign * (∫ τ in q..t, high τ) = δ ∧ δ / 2 ≤ sign * (∫ τ in Ioc q t, low τ) := by
  intro aScale clock I θ G hClock he hCenter hFrame hDet hCell hz hΦ hRep hNorm hG₀
  obtain ⟨t, ht, k, hk, hG, hSupport, hCharge, hBefore, hPay⟩ :=
    hu.owned_annularHigh_physicalPayment_or_powerCutoff_charge_with_source_prefix hK hν hmean hδ hB hC hEf hAmp
      scale hscale hM O hO₀ hO e center corner cell hχ hχc hχb z Φ high g g₀ hHit hg
      hClock he hCenter hFrame hDet hCell hz hΦ hRep hNorm hG₀
  exact ⟨t, ht, hPay⟩

#print axioms SolvesOn.owned_annularHigh_physicalPayment_or_powerCutoff_charge_with_source_prefix
#print axioms SolvesOn.owned_annularHigh_physicalPayment_or_powerCutoff_charge

end NavierStokes
