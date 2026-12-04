import PeriodicAffineOwnedSmoothGateCharge
import PeriodicAffineOwnedSmoothGateDebits
import PeriodicAffineInputChartEnergy

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
/-- The three physical estimates pay the input, pressure, and low-output
    terms on the very prefix on which the original source was charged. -/
theorem SolvesOn.owned_smoothDyadicHigh_halfCharge_of_chartEnergy
    {K : Set V} (hK : IsCompact K) {T ν r s origin M A P floor k charge Ef B₀ B₁ amp Bl Bp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hA : 1 ≤ A) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hfloor : floor ≤ M) (hk : 0 < k) (hEf : 0 ≤ Ef) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hAmp : 0 ≤ amp)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (z : ℝ → AffinePacketVectorL2) (Φ : V × ℝ → C³)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (g : ℝ → PhysicalPeriodicSource) (Jinput Jcover : Finset ℤ)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) :
    let rootScale := (scale : ℝ)
    let R := A * rootScale
    let D := affineRetainedInputModes M (4 * R)
    let Jlow := Jcover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    let Jhigh := Jcover \ Jlow
    let w (n : WaveVector) := (periodicDyadicOutputMultiplier Jinput n).re
    ∀ (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1),
    (∀ n, n ≠ 0 → 4 * M ≤ frequencyMagnitude n → frequencyMagnitude n ≤ R → w n = 1) →
    (∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) →
    D ⊆ E → (∀ n ∉ E, periodicDyadicOutputMultiplier Jhigh n = 0) →
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E ∧ periodicDyadicOutputMultiplier Jcover (n + m) = 1) →
    let a := normalizedTime rootScale origin r
    let b := normalizedTime rootScale origin s
    let I := Icc a b
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) I → ContinuousOn center I →
    (∀ τ ∈ I, ‖(e τ).toContinuousLinearMap‖ ≤ Ef ∧ ‖(e τ).symm.toContinuousLinearMap‖ ≤ Ef) →
    (∀ τ ∈ I, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ I, tsupport χ ⊆ affinePosition rootScale (center τ) (e τ) ⁻¹'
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
    (∀ τ ∈ I, AffineHighDerivativeSourceBundle rootScale (e τ) (center τ) (θ τ)
      {n | floor < frequencyMagnitude n} (g τ)) →
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime rootScale origin x))
    let C₁ := 81 * (180 * (3 * ‖spatialTranspose‖ * Ef ^ 2) ^ 2) * B₁
    let C₂ := 58320 * B₀
    let diss := (dissipationMeasure T ν cell u (Ioc r s)).toReal
    let inputDebit := (rootScale * amp * (Real.sqrt (C₁ / A) + Real.sqrt (4 * M / rootScale * C₂))) * diss
    let pressureDebit := (9 * (rootScale * Real.sqrt rootScale) * Real.sqrt (20 / M) * Bp) * diss
    let lowDebit := (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * Bl * Real.sqrt rootScale) * diss
    MemLp G 2 (ownershipTimeMeasure r s) →
    k * charge ≤ |∫ x in Ioc r s, (⟪G x, F x⟫_ℂ).re| →
    inputDebit + pressureDebit + lowDebit ≤ ν * (charge / 2) →
    let c (τ : ℝ) (q : WaveVector) := periodicDyadicOutputMultiplier Jinput q • velocityFourierCoeff
      (fun x => u (x, physicalTime rootScale origin τ)) q
    let v (τ : ℝ) := affineHighOutputReceiver rootScale (e τ) (center τ) (θ τ)
    let high (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ)
      (fun q => periodicDyadicOutputMultiplier Jhigh q • lerayMode q (v τ q))).re
    IntegrableOn high (Ioc a b) ∧ charge / 2 ≤ |∫ τ in Ioc a b, high τ| := by
  intro rootScale R D Jlow Jhigh w hw hGate hSupport hE hPad hSum a b I he hc hFrame hdet hCell hz hΦ hrep
    Ψ θ hCap hNorm hDeriv hLowCap hPressCap hSource F G C₁ C₂ diss inputDebit pressureDebit lowDebit
    hOwn hCharge hDebits c v high
  have hScalePos : 0 < rootScale := zero_lt_one.trans_le hscale
  have hab : a ≤ b := normalizedTime_monotone rootScale origin hrs
  have hθ (τ : ℝ) (hτ : τ ∈ I) : ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ) :=
    ⟨hχ.smul ((contDiff_projectedCutoffAdjointSlice hK z hz Φ hΦ hrep hτ).of_le (by simp)), hχc.smul_right⟩
  have hθCell (τ : ℝ) (hτ : τ ∈ I) :
      tsupport (θ τ) ⊆ affinePosition rootScale (center τ) (e τ) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)} := by
    have hSupp : Function.support (θ τ) ⊆ Function.support χ := by
      intro y hy hzero
      apply hy
      change χ y = 0 at hzero
      simp only [θ, hzero, zero_smul]
    exact (closure_mono hSupp).trans (hCell τ hτ)
  have hΘC : ContinuousOn (fun p : ℝ × Space => θ p.1 p.2) (I ×ˢ univ) := by
    have hΦ' := hΦ.comp ((chart.symm.continuous.comp continuous_snd).prodMk continuous_fst).continuousOn
      (fun q (hq : q ∈ I ×ˢ (univ : Set Space)) => ⟨mem_univ _, hq.1⟩)
    exact (hχ.continuous.comp continuous_snd).continuousOn.smul
      (complexPacketRealVelocity.continuous.comp_continuousOn hΦ')
  have hθZero (τ : ℝ) (_ : τ ∈ I) (y : Space) (hy : y ∉ tsupport χ) : θ τ y = 0 := by
    simp only [θ, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hInputSupport (n : WaveVector) (hn : periodicDyadicOutputMultiplier Jinput n ≠ 0) :
      M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R := by
    apply hSupport
    intro hzero
    have hg := periodicDyadicOutputMultiplier_ofReal_re Jinput n
    rw [show (periodicDyadicOutputMultiplier Jinput n).re = 0 from hzero, Complex.ofReal_zero] at hg
    exact hn hg.symm
  obtain ⟨⟨hRet, _⟩, hInput⟩ := hu.abs_integral_smoothInput_sourceError_le_dissipation_of_chartEnergy
    (origin := origin) hν hr hrs hs scale hscale hA hM hEf hB₀ hB₁ hAmp hk w hw hGate e center corner cell
    z θ {n | floor < frequencyMagnitude n} g hCap hFrame hdet hθ hθCell hNorm hDeriv hSource hOwn
  obtain ⟨_, hPressure⟩ := hu.abs_integral_owned_smoothDyadicPressure_le_dissipation hK
    (R := R) (origin := origin) hν hScalePos hM hr hrs hs e center corner cell z Φ hχ hχc E Jinput hw hSupport
    he hc hdet hCell hz hΦ hrep hPressCap
  obtain ⟨hLow, hLowDebit⟩ := hu.abs_integral_owned_smoothDyadicLow_le_dissipation
    (origin := origin) hν hScalePos (zero_lt_one.trans_le hM) hP hr hrs hs e center corner cell θ (tsupport χ) hχc E hE₀ hE
    Jinput Jcover hInputSupport he hc hΘC hθZero hdet hθCell hLowCap
  have hTime : MapsTo (physicalTime rootScale origin) I (Ico 0 T) := fun _ ht =>
    physicalTime_mem_Ico hScalePos.ne' hr hs ht
  have ha : physicalTime (scale : ℝ) origin a = r := physicalTime_normalizedTime hScalePos.ne' origin r
  have hb : physicalTime (scale : ℝ) origin b = s := physicalTime_normalizedTime hScalePos.ne' origin s
  have hResult := hu.owned_smoothDyadicHigh_halfCharge hK (R := R) (M := M) (floor := floor)
    (left := a) (right := b) (s := a) (t := b) (origin := origin) (charge := charge)
    (inputDebit := inputDebit) (pressureDebit := pressureDebit) (lowDebit := lowDebit)
    hν scale hscale (zero_lt_one.trans_le hM) hfloor hk (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    e he center hc hTime z hz Φ hΦ hrep hχ hχc g Jinput Jcover Jlow Jhigh E
    (periodicDyadicOutputMultiplier_split_collar Jcover P).1 hPad hw hSupport hSource
    (fun n hn m hm hne => (hSum n hn m hm hne).1) (fun n hn m hm hne => (hSum n hn m hm hne).2)
  dsimp only at hResult
  rw [ha, hb] at hResult
  refine hResult hRet hLow hCharge ?_ hPressure hLowDebit hDebits
  exact hInput.trans_eq (by dsimp only [inputDebit]; ring)

end NavierStokes
