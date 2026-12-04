import PeriodicRecordedAffineAnnularRetainedInputWork
import PeriodicRecordedAffineAnnularSmoothInputDebit
import PeriodicAffineOwnedSmoothGateDebits

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
/-- The actual projected ownership hit pays the two input tails and its
    matching pressure and low output on the same physical prefix. Its
    resulting smooth high work is the test used by the sampled collars. -/
theorem SolvesOn.owned_annular_smoothDyadicHigh_halfCharge_of_chartEnergy
    {K : Set V} (hK : IsCompact K) {T ν r s origin M A P floor k charge Ef B₀ B₁ amp Bl Bp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hA : 1 ≤ A) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hfloor : floor ≤ M) (hk : 0 < k) (hEf : 0 ≤ Ef) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hAmp : 0 ≤ amp)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (z : ℝ → AffinePacketVectorL2) (Φ : V × ℝ → C³)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (g : ℝ → PhysicalPeriodicSource) (Jinput Jcover : Finset ℤ)
    (O E : Finset WaveVector) (hOE : O ⊆ E) (hE₀ : (0 : WaveVector) ∉ E) :
    let aScale := (scale : ℝ)
    let R := A * aScale
    let D := affineRetainedInputModes M (4 * R)
    let Jlow := Jcover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    let Jhigh := Jcover \ Jlow
    let w (n : WaveVector) := (periodicDyadicOutputMultiplier Jinput n).re
    ∀ (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1),
    (∀ n, n ≠ 0 → 4 * M ≤ frequencyMagnitude n → frequencyMagnitude n ≤ R → w n = 1) →
    (∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) →
    D ⊆ E → (∀ n ∈ D, ∀ m ∈ D, periodicDyadicOutputMultiplier Jhigh (n + m) ≠ 0 → n + m ∈ O) →
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E ∧ periodicDyadicOutputMultiplier Jcover (n + m) = 1) →
    let a := normalizedTime aScale origin r
    let b := normalizedTime aScale origin s
    let I := Icc a b
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) I → ContinuousOn center I →
    (∀ τ ∈ I, ‖(e τ).toContinuousLinearMap‖ ≤ Ef ∧ ‖(e τ).symm.toContinuousLinearMap‖ ≤ Ef) →
    (∀ τ ∈ I, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ I, tsupport χ ⊆ affinePosition aScale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ I, z τ ∈ packetFourierBand K) → ContinuousOn Φ (univ ×ˢ I) →
    (∀ τ ∈ I, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³)) →
    let Ψ (τ : ℝ) (y : Space) := complexPacketRealVelocity (Φ (chart.symm y, τ))
    let θ (τ : ℝ) (y : Space) := χ y • Ψ τ y
    (∀ τ ∈ I, ‖z τ‖ ≤ amp) →
    (∀ τ ∈ I, (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B₀ * ‖z τ‖ ^ 2) →
    (∀ τ ∈ I, (∫ y, ‖fderiv ℝ (θ τ) y‖ ^ 2) ≤ B₁ * ‖z τ‖ ^ 2) →
    (∀ τ ∈ I, Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ Bl) →
    (∀ τ ∈ I, Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ τ y)| ^ 2) ≤ Bp) →
    (∀ τ ∈ I, AffineHighDerivativeSourceBundle aScale (e τ) (center τ) (θ τ)
      {n | floor < frequencyMagnitude n} (g τ)) →
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) •
      physicalAnnularOutputProjection O (g (normalizedTime aScale origin x)))
    let C₁ := 81 * (180 * (3 * ‖spatialTranspose‖ * Ef ^ 2) ^ 2) * B₁
    let C₂ := 58320 * B₀
    let diss := (dissipationMeasure T ν cell u (Ioc r s)).toReal
    let inputDebit := (aScale * amp * (Real.sqrt (C₁ / A) + Real.sqrt (4 * M / aScale * C₂))) * diss
    let pressureDebit := (9 * (aScale * Real.sqrt aScale) * Real.sqrt (20 / M) * Bp) * diss
    let lowDebit := (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * Bl * Real.sqrt aScale) * diss
    MemLp G 2 (ownershipTimeMeasure r s) →
    k * charge ≤ |∫ x in Ioc r s, (⟪G x, F x⟫_ℂ).re| →
    inputDebit + pressureDebit + lowDebit ≤ ν * (charge / 2) →
    let c (τ : ℝ) (q : WaveVector) := periodicDyadicOutputMultiplier Jinput q • velocityFourierCoeff
      (fun x => u (x, physicalTime aScale origin τ)) q
    let v (τ : ℝ) := affineHighOutputReceiver aScale (e τ) (center τ) (θ τ)
    let high (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ)
      (fun q => periodicDyadicOutputMultiplier Jhigh q • lerayMode q (v τ q))).re
    IntegrableOn high (Ioc a b) ∧ charge / 2 ≤ |∫ τ in Ioc a b, high τ| := by
  intro aScale R D Jlow Jhigh w hw hGate hSupport hE hHigh hSum a b I he hc hFrames hdet hCell hz hΦ hrep
    Ψ θ hCap hNorm hDeriv hLowCap hPressCap hSource F G C₁ C₂ diss inputDebit pressureDebit lowDebit
    hOwn hCharge hDebits c v high
  have haScale : 0 < aScale := zero_lt_one.trans_le hscale
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hθ (τ : ℝ) (hτ : τ ∈ I) : ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ) :=
    ⟨hχ.smul ((contDiff_projectedCutoffAdjointSlice hK z hz Φ hΦ hrep hτ).of_le (by simp)), hχc.smul_right⟩
  have hθCell (τ : ℝ) (hτ : τ ∈ I) : tsupport (θ τ) ⊆ affinePosition aScale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)} := by
    have hSupport : Function.support (θ τ) ⊆ Function.support χ := by
      intro y hy hzero
      exact hy (show θ τ y = 0 by simp [θ, hzero])
    exact (closure_mono hSupport).trans (hCell τ hτ)
  have hΘC : ContinuousOn (fun q : ℝ × Space => θ q.1 q.2) (I ×ˢ univ) := by
    have hΦ' := hΦ.comp ((chart.symm.continuous.comp continuous_snd).prodMk continuous_fst).continuousOn
      (fun q (hq : q ∈ I ×ˢ (univ : Set Space)) => ⟨mem_univ _, hq.1⟩)
    exact (hχ.continuous.comp continuous_snd).continuousOn.smul
      (complexPacketRealVelocity.continuous.comp_continuousOn hΦ')
  have hθZero (τ : ℝ) (_ : τ ∈ I) (y : Space) (hy : y ∉ tsupport χ) : θ τ y = 0 := by
    simp only [θ, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  let GRet (x : ℝ) := physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) (G x)
  obtain ⟨⟨hRet, _⟩, hInput⟩ := hu.abs_integral_annularSmoothInput_sourceError_le_dissipation_of_chartEnergy
    (origin := origin) hν hr hrs hs scale hscale hA hM hEf hB₀ hB₁ hAmp hk O w hw hGate e center corner cell
    z θ {n | floor < frequencyMagnitude n} g hCap hFrames hdet hθ hθCell hNorm hDeriv hSource hOwn
  change MemLp GRet 2 (ownershipTimeMeasure r s) at hRet
  have hRetEq (x : ℝ) : GRet x = k • ((((scale : ℝ) : ℂ) ^ 2) • physicalAnnularOutputProjection O
      (physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw)
        (g (normalizedTime aScale origin x)))) := by
    simp only [GRet, G, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, physicalAnnularOutputProjection_commutes_sourceRealMultiplier]
  obtain ⟨hPress, hPressure⟩ := hu.abs_integral_owned_smoothDyadicPressure_le_dissipation hK
    (R := R) (origin := origin) hν haScale hM hr hrs hs e center corner cell z Φ hχ hχc O Jinput hw hSupport
    he hc hdet hCell hz hΦ hrep hPressCap
  let wLow (q : WaveVector) := if q ∈ O then periodicDyadicOutputMultiplier Jlow q else 0
  obtain ⟨_, hLowNorm, _, hLowSupport, _⟩ := periodicDyadicOutputMultiplier_split_collar Jcover P
  have hwLow (q : WaveVector) : ‖wLow q‖ ≤ 1 := by
    by_cases hq : q ∈ O
    · rw [show wLow q = periodicDyadicOutputMultiplier Jlow q from if_pos hq]
      exact hLowNorm q
    · simp [wLow, hq]
  have hwLow₀ (q : WaveVector) (hq : P < frequencyMagnitude q) : wLow q = 0 := by
    have hzero : periodicDyadicOutputMultiplier Jlow q = 0 := hLowSupport q hq
    simp [wLow, hzero]
  have hOff (τ : ℝ) (q : WaveVector) (hq : q ∉ D) : c τ q = 0 := by
    have hw₀ : w q = 0 := by
      by_contra h
      exact hq ((mem_affineRetainedInputModes (zero_lt_one.trans_le hM).le).mpr (hSupport q h))
    have hzero : periodicDyadicOutputMultiplier Jinput q = 0 := by
      rw [← periodicDyadicOutputMultiplier_ofReal_re, show (periodicDyadicOutputMultiplier Jinput q).re = 0 from hw₀,
        Complex.ofReal_zero]
    simp [c, hzero]
  have hLow := hu.abs_integral_retained_affineWeightedInputsLowOutput_le_dissipation
    (R := 4 * R) (origin := origin) hν haScale (zero_lt_one.trans_le hM) hP hr hrs hs e center corner cell
    θ (tsupport χ) hχc univ E hE₀ hE (periodicDyadicOutputMultiplier Jinput)
    (norm_periodicDyadicOutputMultiplier_le_one Jinput) wLow hwLow hwLow₀ he hc hΘC hθZero hdet hθCell hLowCap
  simp only [mem_univ, Finset.filter_true] at hLow
  let part (τ : ℝ) (q : WaveVector) := if q ∈ D then c τ q else 0
  let work (τ : ℝ) := (periodicConvectionWork E (part τ) (part τ) (affineRetainedWeightedOutputReceiver E wLow (v τ))).re
  let low (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ) (affineRetainedWeightedOutputReceiver E wLow (v τ))).re
  change IntegrableOn work (Ioc a b) ∧ ν * |∫ τ in Ioc a b, work τ| ≤ lowDebit at hLow
  have hLowEq : work = low := by
    funext τ
    unfold work low part
    rw [periodicConvectionWork_restrict_supported_inputs_eq E D D _ _ _ (hOff τ) (hOff τ)]
  rw [hLowEq] at hLow
  have hTime : MapsTo (physicalTime aScale origin) I (Ico 0 T) := fun _ ht =>
    physicalTime_mem_Ico haScale.ne' hr hs ht
  have ha : physicalTime (scale : ℝ) origin a = r := physicalTime_normalizedTime haScale.ne' origin r
  have hb : physicalTime (scale : ℝ) origin b = s := physicalTime_normalizedTime haScale.ne' origin s
  have hHalf := hu.owned_annular_retainedInput_add_pressure_eq_integrated_work hK scale hscale
    (zero_lt_one.trans_le hM) hfloor hk (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab e center hTime
    z hz Φ hΦ hrep hχ hχc g w hw hSupport O E hOE hSource (fun n hn m hm h => (hSum n hn m hm h).1)
  dsimp only at hHalf
  rw [ha, hb] at hHalf
  let GRet' (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • physicalAnnularOutputProjection O
    (physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw)
      (g (normalizedTime aScale origin x))))
  have hG : GRet = GRet' := funext hRetEq
  have hRet' : MemLp GRet' 2 (ownershipTimeMeasure r s) := hG ▸ hRet
  obtain ⟨hFull, hSigned⟩ := hHalf hRet' (by simpa only [w, periodicDyadicOutputMultiplier_ofReal_re] using hPress)
  simp only [w, periodicDyadicOutputMultiplier_ofReal_re] at hFull hSigned
  have hInput' : ν * |(∫ x in Ioc r s, (⟪G x, F x⟫_ℂ).re) -
      ∫ x in Ioc r s, (⟪GRet' x, F x⟫_ℂ).re| ≤ k * inputDebit := by
    rw [← hG]
    exact hInput.trans_eq (by dsimp only [inputDebit]; ring)
  exact retained_annular_smoothHigh_halfCharge hν hk O E D hOE Jcover P c v (fun τ _ => hOff τ)
    (fun n hn m hm h => (hSum n hn m hm h).2) hHigh hFull hLow.1 hSigned hCharge hInput' hPressure hLow.2 hDebits

#print axioms SolvesOn.owned_annular_smoothDyadicHigh_halfCharge_of_chartEnergy

end NavierStokes
