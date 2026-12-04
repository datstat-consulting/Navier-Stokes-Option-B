import PeriodicRecordedAffineAnnularOwnedGateCharge
import PeriodicRecordedAffineAnnularRetainedHighGate
import PeriodicAffineOwnedThreeWorkWindow
import PeriodicAffineCollarPreassignedStage

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "chart" => (EuclideanSpace.equiv (Fin 3) ℝ)
local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5900000 in
/-- The signed annular ownership hit charges the preassigned sampled section
    on the original last-lower prefix ending at the owned first hit. -/
theorem SolvesOn.exists_charged_sampledCollarChart_of_owned_annular_highHit
    {K : Set V} (hK : IsCompact K) {T ν r s reset upperScale origin q b M A P ρ U floor bound δ Ef B₀ B₁ amp Bl Bp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (hqb : q ≤ b)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hUpper : 0 ≤ upperScale) (hScaleUpper : (scale : ℝ) ≤ upperScale)
    (hA : 1 ≤ A) (hM : 1 ≤ M) (hP : 1 ≤ P) (hfloor : floor ≤ M)
    (hEf : 0 ≤ Ef) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hAmp : 0 ≤ amp) (hBl : 0 ≤ Bl) (hBp : 0 ≤ Bp)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (z : ℝ → Packet) (Φ : V × ℝ → C³)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (sampled : AffineSampledCollarSection) (cover : Finset ℤ) (O : Finset WaveVector)
    (hOE : O ⊆ sampled.modes) (hE₀ : (0 : WaveVector) ∉ sampled.modes)
    (hBand : sampled.outputBands = cover \ cover.filter (fun j => 4 * periodicDyadicScale j ≤ P))
    (hlo : ρ ≤ P / 4) (hhi : 8 * (A * (scale : ℝ)) ≤ U)
    (hO : ∀ n, ρ ≤ frequencyMagnitude n → frequencyMagnitude n ≤ U → n ∈ O)
    (high : ℝ → ℝ) (g g₀ : ℝ → PhysicalPeriodicSource)
    (hHit : OwnedHighConvectionSourceHitData hu scale origin q b floor bound δ high g)
    (hg : g = physicalAnnularOutputProjection O ∘ g₀) :
    let aScale := (scale : ℝ)
    let R := A * aScale
    let clock := physicalTime aScale origin
    let I := Icc q b
    let w (n : WaveVector) := (periodicDyadicOutputMultiplier sampled.inputBands n).re
    let D := affineRetainedInputModes M (4 * R)
    (∀ n, w n ∈ Icc (0 : ℝ) 1) →
    (∀ n, n ≠ 0 → 4 * M ≤ frequencyMagnitude n → frequencyMagnitude n ≤ R → w n = 1) →
    (∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) →
    D ⊆ sampled.modes →
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ sampled.modes ∧ periodicDyadicOutputMultiplier cover (n + m) = 1) →
    r ≤ clock q → clock b ≤ s → reset ≤ clock q →
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) I → ContinuousOn center I →
    (∀ τ ∈ I, ‖(e τ).toContinuousLinearMap‖ ≤ Ef ∧ ‖(e τ).symm.toContinuousLinearMap‖ ≤ Ef) →
    (∀ τ ∈ I, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ I, tsupport χ ⊆ affinePosition aScale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ I, z τ ∈ packetFourierBand K) → ContinuousOn Φ (univ ×ˢ I) →
    (∀ τ ∈ I, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³)) →
    let Ψ (τ : ℝ) (y : Space) := complexPacketRealVelocity (Φ ((chart).symm y, τ))
    let θ (τ : ℝ) (y : Space) := χ y • Ψ τ y
    (∀ τ ∈ I, ‖z τ‖ ≤ amp) →
    (∀ τ ∈ I, (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B₀ * ‖z τ‖ ^ 2) →
    (∀ τ ∈ I, (∫ y, ‖fderiv ℝ (θ τ) y‖ ^ 2) ≤ B₁ * ‖z τ‖ ^ 2) →
    (∀ τ ∈ I, Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ Bl) →
    (∀ τ ∈ I, Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ τ y)| ^ 2) ≤ Bp) →
    (∀ τ ∈ I, AffineHighDerivativeSourceBundle aScale (e τ) (center τ) (θ τ)
      {n | floor < frequencyMagnitude n} (g₀ τ)) →
    let C₁ := 81 * (180 * (3 * ‖spatialTranspose‖ * Ef ^ 2) ^ 2) * B₁
    let C₂ := 58320 * B₀
    let inputCoef := aScale * amp * (Real.sqrt (C₁ / A) + Real.sqrt (4 * M / aScale * C₂))
    let pressureCoef := 9 * (aScale * Real.sqrt aScale) * Real.sqrt (20 / M) * Bp
    let lowCoef := 36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * Bl * Real.sqrt aScale
    (inputCoef + pressureCoef + lowCoef) * (dissipationMeasure T ν cell u (Ioc r s)).toReal ≤ ν * (δ / 2) →
    ∃ t ∈ Ioo q b,
      let d : AffineSampledCollarChart := ⟨origin, q, t, cell, e, center, Φ⟩
      IntegrableOn (d.highWork sampled u χ aScale) (Ioc q t) ∧
      d.IsCharged sampled u χ T ν aScale reset (clock b) δ
        (upperScale * (dissipationMeasure T ν 0 u (Ioc r s)).toReal) := by
  intro aScale R clock I w D hw hGate hSupport hD hSum hLeft hRight hReset he hc hFrames hDet hCell hBandZ hΦ hRep
    Ψ θ hCap hNorm hDer hLowCap hPressCap hSource C₁ C₂ inputCoef pressureCoef lowCoef hBudget
  have haScale : 0 < aScale := zero_lt_one.trans_le hscale
  have hHigh : ∀ n ∈ D, ∀ m ∈ D, periodicDyadicOutputMultiplier sampled.outputBands (n + m) ≠ 0 → n + m ∈ O := by
    have h := annular_mem_of_retained_smoothHigh_output (Mchart := 0) (M := M)
      (zero_le_one.trans hM) le_rfl (by simpa using hlo) (by simpa [R] using hhi) O hO cover
    simpa only [D, R, hBand] using h
  obtain ⟨t, ht, k, hk, hG, _, hCharge, _⟩ := hHit.exists_normalized_prefix
  let d : AffineSampledCollarChart := ⟨origin, q, t, cell, e, center, Φ⟩
  have hqt : q < t := ht.1
  have hIncl : Icc q t ⊆ I := Icc_subset_Icc_right ht.2.le
  have hrt : r ≤ clock q := hLeft
  have hts : clock t ≤ s := (physicalTime_monotone aScale origin ht.2.le).trans hRight
  have hClock : clock q ≤ clock t := physicalTime_monotone aScale origin hqt.le
  have htT : clock t < T := hts.trans_lt hs
  have hInv (v : ℝ) : normalizedTime aScale origin (clock v) = v := by
    dsimp only [clock, normalizedTime, physicalTime]
    field_simp [haScale.ne']
    ring
  let μ := dissipationMeasure T ν cell u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le cell
  have hDiss :
      (μ (Ioc (clock q) (clock t))).toReal ≤ (μ (Ioc r s)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Ioc_subset_Ioc hrt hts))
  have hCoef : 0 ≤ inputCoef + pressureCoef + lowCoef := by
    dsimp only [inputCoef, pressureCoef, lowCoef]
    positivity
  have hDebits :
      inputCoef * (μ (Ioc (clock q) (clock t))).toReal +
        pressureCoef * (μ (Ioc (clock q) (clock t))).toReal +
        lowCoef * (μ (Ioc (clock q) (clock t))).toReal ≤ ν * (δ / 2) := by
    rw [← add_mul, ← add_mul]
    exact (mul_le_mul_of_nonneg_left hDiss hCoef).trans hBudget
  let I' := Icc (normalizedTime aScale origin (clock q)) (normalizedTime aScale origin (clock t))
  have hSub : I' ⊆ I := by simpa only [I', hInv] using hIncl
  let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) •
    physicalAnnularOutputProjection O (g₀ (normalizedTime aScale origin x)))
  have hGmem : MemLp G 2 (ownershipTimeMeasure (clock q) (clock t)) := by
    obtain ⟨hm, _⟩ := hG
    simpa only [G, hg, Function.comp_apply] using hm
  have hGcharge : k * δ ≤ |∫ x in Ioc (clock q) (clock t),
      (⟪G x, normalizedFourierSourceAt hu zero_lt_one 0 x⟫_ℂ).re| := by
    rw [show |∫ x in Ioc (clock q) (clock t), (⟪G x, normalizedFourierSourceAt hu zero_lt_one 0 x⟫_ℂ).re| =
      k * δ from by simpa only [G, hg, Function.comp_apply] using hCharge]
  have hGateCharge := hu.owned_annular_smoothDyadicHigh_halfCharge_of_chartEnergy hK hν
    (hr.trans hLeft) hClock htT scale hscale hA hM hP hfloor (zero_lt_one.trans_le hk)
    hEf hB₀ hB₁ hAmp e center corner cell z Φ hχ hχc g₀ sampled.inputBands cover O sampled.modes hOE hE₀
    hw hGate hSupport hD (by simpa only [hBand] using hHigh) hSum
    (he.mono hSub) (hc.mono hSub) (fun v hv => hFrames v (hSub hv)) (fun v hv => hDet v (hSub hv))
    (fun v hv => hCell v (hSub hv)) (fun v hv => hBandZ v (hSub hv))
    (hΦ.mono fun _ hv => ⟨hv.1, hSub hv.2⟩) (fun v hv => hRep v (hSub hv))
    (fun v hv => hCap v (hSub hv)) (fun v hv => hNorm v (hSub hv)) (fun v hv => hDer v (hSub hv))
    (fun v hv => hLowCap v (hSub hv)) (fun v hv => hPressCap v (hSub hv))
    (fun v hv => hSource v (hSub hv)) hGmem hGcharge hDebits
  have hHighWork : IntegrableOn (d.highWork sampled u χ aScale) (Ioc q t) ∧
      δ / 2 ≤ |∫ v in Ioc q t, d.highWork sampled u χ aScale v| := by
    have hq' : normalizedTime (scale : ℝ) origin (clock q) = q := hInv q
    have ht' : normalizedTime (scale : ℝ) origin (clock t) = t := hInv t
    dsimp only at hGateCharge
    rw [hq', ht', ← hBand] at hGateCharge
    exact hGateCharge
  exact ⟨t, ht, hHighWork.1, d.isCharged_of_blockDissipation sampled χ hu hν.le hr hs
    hUpper hScaleUpper hrt hts hReset hqt (physicalTime_monotone aScale origin ht.2.le) hHighWork.2⟩

#print axioms SolvesOn.exists_charged_sampledCollarChart_of_owned_annular_highHit

end NavierStokes
