import PeriodicRecordedAffineAnnularCollarCharge
import PeriodicAffineOwnedSmoothGateParameters
import PeriodicAffineOwnedSmoothGateSampling
import PeriodicRecurrentAnnularSeedEnvelope

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "chart" => (EuclideanSpace.equiv (Fin 3) ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Before the seeded retest, reserve a symmetric annulus containing the
    detector band and the effective smooth high outputs. On the last-lower
    window the original projected source then yields a physical dissipation
    debit or charges the preassigned sample section on its owned prefix. -/
theorem SolvesOn.exists_preassigned_annularCollarCharge_of_owned_highHit
    {K : Set V} (hK : IsCompact K) {T ν Ef δ amp budget ratio detLo detHi : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hEf : 0 ≤ Ef) (hδ : 0 < δ) (hAmp : 0 ≤ amp) (hBudget : 0 < budget)
    (hRatio : 1 ≤ ratio) (hDetLo : 0 < detLo) (hDetHi : 0 ≤ detHi)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχb : ∀ x, |χ x| ≤ 1) :
    ∃ radius ≥ (1 : ℝ), ∃ Rseed > (1 : ℝ), ∃ lo > (0 : ℝ), ∃ hi < 768 * Rseed,
    ∃ R₀ ≥ (0 : ℝ), ∃ A ≥ (1 : ℝ), ∃ m > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1,
    ∃ Λroot ≥ (1 : ℝ), ∃ Λscale ≥ (1 : ℝ),
      ∀ {root : ℝ}, Λroot ≤ root → ∀ (scale : ℝˣ), Λscale ≤ (scale : ℝ) →
      root ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root →
      let aScale := (scale : ℝ)
      let R := A * aScale
      let M := m * aScale
      let Mchart := aScale ^ (5 / 9 : ℝ)
      let P := ρ * aScale
      let lower := lo * aScale
      let upper := R₀ * aScale
      let O := (annularCutoffModes upper).filter (fun n => lower ≤ frequencyMagnitude n)
      let cutoff := scaledCutoff radius χ
      1 ≤ M ∧ Mchart ≤ M ∧ RecurrentBlockBandExit.heatInputFloor root ≤ M / 16 ∧
      lo * root ≤ lower ∧ upper ≤ hi * root ∧ Mchart < lower ∧
      (∀ n ∈ O, lower ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ upper) ∧
      (∀ n, -n ∈ O ↔ n ∈ O) ∧
      (∀ n, detLo * aScale ≤ frequencyMagnitude n → frequencyMagnitude n ≤ detHi * aScale → n ∈ O) ∧
      O ⊆ recurrentAnnularSeedEnvelope Rseed root ∧
      (annularCutoffModes (upper + Mchart)).filter (fun n => lower - Mchart ≤ frequencyMagnitude n) ⊆
        recurrentAnnularSeedEnvelope Rseed root ∧
      ∃ (Jinput Jcover : Finset ℤ) (E : Finset WaveVector),
        let Jhigh := Jcover \ Jcover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
        let J : Fin 3 → Finset ℤ := ![Jinput, Jinput, Jhigh]
        let pS := periodicSmoothConvectionMultipliers J
        (0 : WaveVector) ∉ E ∧ O ⊆ E ∧
        (∀ n ∉ E, periodicDyadicOutputMultiplier Jinput n = 0 ∧ periodicDyadicOutputMultiplier Jhigh n = 0) ∧
        (∀ n, (periodicDyadicOutputMultiplier Jinput n).re ≠ 0 →
          M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) ∧
        (∀ i k, (∃ n ∈ periodicDyadicBandModes k, pS i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) ∧
        (∀ k, (∃ n ∈ periodicDyadicBandModes k, pS 2 n ≠ 0) →
          (ρ / 16) * aScale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ (32 * A) * aScale) ∧
        ∀ (sampled : AffineSampledCollarSection), sampled.modes = E →
          sampled.inputBands = Jinput → sampled.outputBands = Jhigh →
        ∀ {origin q b reset bound : ℝ},
        let clock := physicalTime aScale origin
        let I := Icc q b
        q < b → 0 ≤ clock q → clock b < T → reset ≤ clock q →
        ∀ (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space),
        ContinuousOn (fun t => (e t).toContinuousLinearMap) I → ContinuousOn center I →
        (∀ t ∈ I, ‖(e t).toContinuousLinearMap‖ ≤ Ef ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ Ef) →
        (∀ t ∈ I, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        (∀ t ∈ I, tsupport cutoff ⊆ affinePosition aScale (center t) (e t) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
        ∀ (z : ℝ → Packet) (Φ : V × ℝ → C³),
        (∀ t ∈ I, z t ∈ packetFourierBand K) → (∀ t ∈ I, ‖z t‖ ≤ amp) →
        ContinuousOn Φ (univ ×ˢ I) →
        (∀ t ∈ I, (fun y => Φ (y, t)) =ᵐ[(volume : Measure V)]
          (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
        ∀ (high : ℝ → ℝ) (g g₀ : ℝ → PhysicalPeriodicSource),
        OwnedHighConvectionSourceHitData hu scale origin q b Mchart bound δ high g →
        g = physicalAnnularOutputProjection O ∘ g₀ →
        (∀ t ∈ I, AffineHighDerivativeSourceBundle aScale (e t) (center t)
          (fun y => cutoff y • complexPacketRealVelocity (Φ ((chart).symm y, t)))
          {n | Mchart < frequencyMagnitude n} (g₀ t)) →
        budget * aScale⁻¹ ≤ (dissipationMeasure T ν cell u (Ioc (clock q) (clock b))).toReal ∨
        ∃ t ∈ Ioo q b,
          let d : AffineSampledCollarChart := ⟨origin, q, t, cell, e, center, Φ⟩
          IntegrableOn (d.highWork sampled u cutoff aScale) (Ioc q t) ∧
          d.IsCharged sampled u cutoff T ν aScale reset (clock b) δ budget := by
  obtain ⟨B₀, hB₀, B₁, hB₁, D, hDcut, A, hA, m, hm, radius, hRadius, ρ, hρ, Λscale, hΛscale,
      hAllocate, hCaps⟩ := exists_owned_scaledCutoff_smoothHigh_parameters hK hχ hc hχb hEf hν hδ hAmp
      hBudget.le (by norm_num : (5 / 9 : ℝ) < 1)
  let lo := min (ρ / 8) detLo
  let R₀ := max (8 * A) detHi
  let hi := R₀ * ratio
  let Rseed := 2 + hi
  have hlo : 0 < lo := lt_min (div_pos hρ.1 (by norm_num)) hDetLo
  have hR₀ : 0 ≤ R₀ := hDetHi.trans (le_max_right _ _)
  have hhi₀ : 0 ≤ hi := mul_nonneg hR₀ (zero_le_one.trans hRatio)
  have hRseed : 1 < Rseed := by dsimp only [Rseed]; linarith
  have hhi : hi < 768 * Rseed := by dsimp only [Rseed]; linarith
  obtain ⟨Λroot, hΛroot, hEnvelope⟩ := exists_recurrentAnnularSeedEnvelope_contains_annulus_and_collar
    (γ := (5 / 9 : ℝ)) hlo hhi (zero_lt_one.trans_le hRatio) (by norm_num) (by norm_num)
  refine ⟨radius, hRadius, Rseed, hRseed, lo, hlo, hi, hhi, R₀, hR₀, A, hA, m, hm, ρ, hρ,
    Λroot, hΛroot, Λscale, hΛscale, ?_⟩
  intro root hLargeRoot scale hLarge hRoot hCompare aScale R M Mchart P lower upper O cutoff
  have hscale : 1 ≤ aScale := hΛscale.trans hLarge
  have haScale : 0 < aScale := zero_lt_one.trans_le hscale
  have hR : 0 ≤ R := mul_nonneg (zero_le_one.trans hA) haScale.le
  obtain ⟨hM, hMchart, hFloor, _, hP, _, _⟩ :=
    hAllocate hRoot hLarge (dissipation := 0) le_rfl (by simpa only [mul_zero] using hBudget.le)
  have hLower : lo * root ≤ lower := mul_le_mul_of_nonneg_left hRoot hlo.le
  have hUpper : upper ≤ hi * root := (mul_le_mul_of_nonneg_left hCompare hR₀).trans_eq
    (mul_assoc _ _ _).symm
  have hLowerPos : 0 < lower := mul_pos hlo haScale
  have hOMem (n : WaveVector) (hl : lower ≤ frequencyMagnitude n) (hh : frequencyMagnitude n ≤ upper) : n ∈ O := by
    have hne : n ≠ 0 := by
      intro hn
      have hzero : frequencyMagnitude n = 0 := by simp [hn, frequencyMagnitude, waveLengthSq]
      exact (hLowerPos.trans_le hl).ne' hzero
    exact Finset.mem_filter.mpr ⟨mem_annularCutoffModes.mpr ⟨hne, hh⟩, hl⟩
  have hOOut (n : WaveVector) (hn : n ∈ O) : lower ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ upper :=
    ⟨(Finset.mem_filter.mp hn).2, (mem_annularCutoffModes.mp (Finset.mem_filter.mp hn).1).2⟩
  have hOSym (n : WaveVector) : -n ∈ O ↔ n ∈ O := neg_mem_annularCutoffModes_filter_lower lower upper n
  have hODet (n : WaveVector) (hl : detLo * aScale ≤ frequencyMagnitude n)
      (hh : frequencyMagnitude n ≤ detHi * aScale) : n ∈ O :=
    hOMem n ((mul_le_mul_of_nonneg_right (min_le_right _ _) haScale.le).trans hl)
      (hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) haScale.le))
  obtain ⟨hAnnulus, hCollar⟩ := hEnvelope root hLargeRoot
  obtain ⟨hMlower, hSeedCollar⟩ := hCollar haScale.le hCompare hLower hUpper
  have hSeedO := hAnnulus O (fun n hn => ⟨hLower.trans (hOOut n hn).1, (hOOut n hn).2.trans hUpper⟩)
  refine ⟨hM, hMchart, hFloor, hLower, hUpper, hMlower, hOOut, hOSym, hODet, hSeedO, hSeedCollar, ?_⟩
  obtain ⟨Jinput, Jcover, E₀, hw, hGate, hSupport, hE₀, hD, hSum, _, hPad, _, hAnalysis, hShell⟩ :=
    exists_owned_smoothDyadicGate_sampling_section (P := P) (zero_lt_one.trans_le hM) hR
  let E := E₀ ∪ O
  have hE : E₀ ⊆ E := Finset.subset_union_left
  have hOE : O ⊆ E := Finset.subset_union_right
  have hEzero : (0 : WaveVector) ∉ E := by
    intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hE₀ hz
    · exact (mem_annularCutoffModes.mp (Finset.mem_filter.mp hz).1).1 rfl
  refine ⟨Jinput, Jcover, E, hEzero, hOE, ?_, hSupport, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨hPad 0 n (fun h => hn (hE h)), hPad 2 n (fun h => hn (hE h))⟩
  · intro i k hk
    exact ⟨(hAnalysis i k hk).1, (hAnalysis i k hk).2.trans hE⟩
  · intro k hk
    obtain ⟨hl, hh⟩ := hShell k hk
    exact ⟨(by dsimp only [P] at hl; linarith only [hl]), (by dsimp only [R] at hh; linarith only [hh])⟩
  intro sampled hModes hInput hOutput origin q b reset bound clock I hqb hq₀ hbT hReset
    e center corner cell he hCenter hFrame hDet hCell z Φ hz hNorm hΦ hRep high g g₀ hHit hg hG₀
  let diss := (dissipationMeasure T ν cell u (Ioc (clock q) (clock b))).toReal
  by_cases hPaid : budget ≤ aScale * diss
  · left
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ haScale).mpr (by simpa only [mul_comm] using hPaid)
  right
  have hBound : aScale * diss ≤ budget := le_of_not_ge hPaid
  obtain ⟨_, _, _, _, _, _, hDebits⟩ := hAllocate hRoot hLarge ENNReal.toReal_nonneg hBound
  have hCut : ContDiff ℝ 1 cutoff :=
    (hχ.comp (radius⁻¹ • ContinuousLinearMap.id ℝ Space).contDiff).of_le (by simp)
  have hCutc : HasCompactSupport cutoff := hasCompactSupport_scaledCutoff hc (zero_lt_one.trans_le hRadius)
  have hSlice (t : ℝ) (ht : t ∈ I) : Continuous (fun y => Φ (y, t)) :=
    continuousOn_univ.mp (hΦ.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ => ⟨mem_univ _, ht⟩))
  have hCap (t : ℝ) (ht : t ∈ I) := hCaps (e t) (hFrame t ht).1 (z t) (hz t ht) (hNorm t ht)
    (fun y => Φ (y, t)) (hSlice t ht) (hRep t ht)
  have hRoof : 8 * R ≤ upper := by
    dsimp only [R, upper, R₀]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) haScale.le
  have hBottom : lower ≤ P / 4 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (ρ / 8) detLo) haScale.le
    dsimp only [lower, lo, P]
    linarith only [h, mul_nonneg hρ.1.le haScale.le]
  have hqr := physicalTime_monotone aScale origin hqb.le
  have hBudgetOrigin : aScale * (dissipationMeasure T ν 0 u (Ioc (clock q) (clock b))).toReal ≤ budget := by
    rw [← hu.dissipationMeasure_Ioc_eq_origin hν.le hq₀ hqr hbT cell]
    exact hBound
  have hGate' : ∀ n, n ≠ 0 → 4 * M ≤ frequencyMagnitude n → frequencyMagnitude n ≤ R →
      (periodicDyadicOutputMultiplier sampled.inputBands n).re = 1 := by simpa only [hInput] using hGate
  have hSupp' : ∀ n, (periodicDyadicOutputMultiplier sampled.inputBands n).re ≠ 0 →
      M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R := by simpa only [hInput] using hSupport
  have hw' : ∀ n, (periodicDyadicOutputMultiplier sampled.inputBands n).re ∈ Icc (0 : ℝ) 1 := by
    simpa only [hInput] using hw
  have hSum' : ∀ n ∈ affineRetainedInputModes M (4 * R), ∀ m ∈ affineRetainedInputModes M (4 * R),
      n + m ≠ 0 → n + m ∈ sampled.modes ∧ periodicDyadicOutputMultiplier Jcover (n + m) = 1 := by
    intro n hn k hk hne
    obtain ⟨hSumE, hFull⟩ := hSum n hn k hk hne
    exact ⟨hModes.symm ▸ hE hSumE, hFull⟩
  obtain ⟨t, ht, hInt, hCharge⟩ := hu.exists_charged_sampledCollarChart_of_owned_annular_highHit
    hK hν hq₀ hbT hqb.le scale hscale haScale.le le_rfl hA hM hP hMchart hEf hB₀ hB₁ hAmp
    (mul_nonneg (Real.sqrt_nonneg _) hAmp) (div_nonneg (mul_nonneg hDcut hAmp) (zero_le_one.trans hRadius))
    e center corner cell z Φ hCut hCutc sampled Jcover O (hModes.symm ▸ hOE) (hModes.symm ▸ hEzero)
    hOutput hBottom hRoof hOMem high g g₀ hHit hg hw' hGate' hSupp' (hModes.symm ▸ hD.trans hE)
    hSum' le_rfl le_rfl hReset he hCenter hFrame hDet hCell hz hΦ hRep hNorm
    (fun v hv => (hCap v hv).2.2.1) (fun v hv => (hCap v hv).2.2.2.1)
    (fun v hv => (hCap v hv).2.2.2.2.1) (fun v hv => (hCap v hv).2.2.2.2.2) hG₀ (by
      simpa only [diss, add_mul] using hDebits)
  exact ⟨t, ht, hInt, ⟨hCharge.1, hCharge.2.1, hCharge.2.2.1,
    hCharge.2.2.2.1.trans hBudgetOrigin, hCharge.2.2.2.2⟩⟩

#print axioms SolvesOn.exists_preassigned_annularCollarCharge_of_owned_highHit

end NavierStokes
