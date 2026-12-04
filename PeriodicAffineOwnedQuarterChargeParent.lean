import PeriodicAffineSmoothGradientParentPrefix
import PeriodicAffineCollarErrorAllocation

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5300000 in
/-- Before the cutoff receiver is chosen, preassign the sample list and
    strict-parent registry for all charged smooth dyadic high subprefixes of the block. -/
theorem exists_preassigned_parent_of_owned_smoothDyadicHigh_halfCharge
    (χ : Space → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) (m : ℕ) (hm : 0 < m) :
    ∃ C ≥ (0 : ℝ), ∀ {ν c D amp δ duration budget : ℝ},
      0 < ν → 0 < c → 0 ≤ D → 0 ≤ amp → 0 < δ → 0 < duration → 0 ≤ budget →
      ∃ Lphase ≥ (0 : ℝ), ∃ Lanchor > (0 : ℝ),
      ∀ {T reset horizon level floor M R origin left right F radius : ℝ}
        {u₀ : Space → Space} {u : Velocity} {π : Pressure},
      ∀ (hu : SolvesOn (before T) ν u₀ u π), reset ∈ Ico 0 T → horizon < T →
      0 < level → 0 < M → 1 ≤ R → floor ≤ M / 16 →
      cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level →
      ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → left ≤ right → 0 ≤ F →
      let rootScale := (scale : ℝ)
      let clock := physicalTime rootScale origin
      let r₀ := clock left
      let s₀ := clock right
      reset ≤ r₀ → s₀ ≤ horizon →
      level ≤ rootScale * ((δ / 4) / (2 * (1 + C * amp) * duration)) →
      ∀ (Jinput Jhigh : Finset ℤ) (E : Finset WaveVector), (0 : WaveVector) ∉ E →
      (∀ n ∉ E, periodicDyadicOutputMultiplier Jinput n = 0 ∧ periodicDyadicOutputMultiplier Jhigh n = 0) →
      (∀ n, (periodicDyadicOutputMultiplier Jinput n).re ≠ 0 →
        M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) →
      let J : Fin 3 → Finset ℤ := ![Jinput, Jinput, Jhigh]
      let p := periodicSmoothConvectionMultipliers J
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) →
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        c * rootScale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * rootScale) →
      ∃ S : Finset GridPhase,
      let A (i : Fin 3) := periodicConvectionActiveGridLabels (p i) S
      ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ (periodicConvectionGridOwnershipInputs (A 0 ∪ A 1)).card ∧
      ∀ {a b : ℝ}, left ≤ a → a < b → b ≤ right → b - a ≤ duration →
      let r := clock a
      let s := clock b
      ∀ (cell : Space) (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
      ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc a b) → ContinuousOn center (Icc a b) →
      (∀ τ ∈ Icc a b, ‖(e τ).toContinuousLinearMap‖ ≤ F ∧ LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
      (∀ y ∈ tsupport χ, ‖y‖ ≤ radius) →
      (∀ τ ∈ Icc a b, tsupport χ ⊆ affinePosition rootScale (center τ) (e τ) ⁻¹'
        {x : Space | ∀ j, x j ∈ Ioc (corner τ j) (corner τ j + 1)}) →
      ∀ (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ Icc a b) →
      let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
      (∀ τ ∈ Icc a b, Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ amp) →
      let v (τ : ℝ) (n : WaveVector) := periodicDyadicOutputMultiplier Jinput n • velocityFourierCoeff
        (fun x => u (x, clock τ)) n
      let out (τ : ℝ) := affineHighOutputReceiver rootScale (e τ) (center τ) (θ τ)
      let work (τ : ℝ) := (periodicConvectionWork E (v τ) (v τ)
        (fun n => periodicDyadicOutputMultiplier Jhigh n • lerayMode n (out τ n))).re
      let Z (τ : ℝ) := A 2 \ periodicReceiverRootFarLabels rootScale (F * radius) Lanchor (center τ) (A 2)
      let H (j : Bool) (τ : ℝ) := (Z τ).biUnion
        (fun z => periodicDiscreteConvectionInputCollar Lphase z (if j then A 1 else A 0))
      (rootScale * (dissipationMeasure T ν cell u (Ioc r s)).toReal ≤ budget →
        δ / 2 ≤ |∫ τ in Ioc a b, work τ| →
        ∃ τ ∈ Ioo a b, ∃ j : Bool, ∃ q ∈ Ioc reset (clock τ),
          let P := periodicConvectionGridOwnershipInputs (H j τ)
          (P, q) ∈ events ∧ AffineStrictParentAtLevel hu reset s level (P, q) ∧
            HeatInputVelocityParent u reset q (4 * R) level P) := by
  let cutoff : V → ℝ := χ ∘ chart
  have hcutoff : (fun y : Space => cutoff (chart.symm y)) = χ := by
    funext y
    simp only [cutoff, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨B, hB, C, hC, hParent⟩ := exists_registered_parent_of_owned_smoothHigh_work_preassigned cutoff
    (hχ.comp chart.continuous) (hχc.comp_homeomorph chart.toHomeomorph) m
  refine ⟨C, hC, ?_⟩
  intro ν c D amp δ duration budget hν hc hD hAmp hδ hDuration hBudget
  obtain ⟨ε, hε, ε₀, hε₀, Lphase, hLphase, Lanchor, hLanchor, hPhase, hAnchor, hDebit⟩ :=
    exists_periodicAffineCollar_error_allocation hm hB hC hc hD hAmp hν hδ hDuration hBudget
  refine ⟨Lphase, hLphase, Lanchor, hLanchor, ?_⟩
  intro T reset horizon level floor M R origin left right F radius u₀ u π hu hReset hHorizon hLevel hM hR hFloor
    hResetPower scale hScale hOuter hF rootScale clock r₀ s₀ hr₀ hs₀ hFrontier Jinput Jhigh E hE₀ hPad hSupport
    J p hBand hWindow
  have hRootScale : 0 < rootScale := zero_lt_one.trans_le hScale
  have hrs₀ : r₀ ≤ s₀ := physicalTime_monotone rootScale origin hOuter
  have hPadJ (i : Fin 3) (n : WaveVector) (hn : n ∉ E) : periodicDyadicOutputMultiplier (J i) n = 0 := by
    fin_cases i
    · exact (hPad n hn).1
    · exact (hPad n hn).1
    · exact (hPad n hn).2
  have hInput (n : WaveVector) (hn : periodicDyadicInverseInputMultiplier Jinput n ≠ 0) :
      M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R := by
    have hw : (periodicDyadicOutputMultiplier Jinput n).re ≠ 0 := by
      intro h0
      have hGate := periodicDyadicOutputMultiplier_ofReal_re Jinput n
      rw [h0, Complex.ofReal_zero] at hGate
      exact hn (by simp [periodicDyadicInverseInputMultiplier, hGate.symm])
    exact ⟨(hSupport n hw).1, (hSupport n hw).2.le⟩
  have hp₀ (n : WaveVector) (hn : p 0 n ≠ 0) :
      M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R := hInput n hn
  have hp₁ (n : WaveVector) (hn : p 1 n ≠ 0) :
      M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R := hInput n hn
  have hQuarter : 0 < δ / 4 := div_pos hδ (by norm_num)
  have hChart := hParent (origin := origin) hu hν hReset hHorizon hLevel hM hR hFloor hResetPower hr₀ hrs₀ hs₀ hRootScale
    E hE₀ J hPadJ hp₀ hp₁ (radius := radius) hc hD hF hLanchor hLphase hε.le hε₀ hAmp hPhase hAnchor
    hQuarter hDuration hFrontier hBand hWindow
  obtain ⟨S, events, hEvents, hFind⟩ := hChart
  refine ⟨S, ?_⟩
  intro A
  refine ⟨events, hEvents, ?_⟩
  intro a b hLeft hab hRight hDurationActual r s cell e center corner he hCenter hFrame hRadius hCell
    Φ hΦ θ hAmpActual v out work Z H hBudgetActual hHalf
  have hrs : r < s := by
    change rootScale⁻¹ ^ 2 * a + origin < rootScale⁻¹ ^ 2 * b + origin
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab (sq_pos_of_pos (inv_pos.mpr hRootScale))) le_rfl
  have hClock (τ : ℝ) : normalizedTime rootScale origin (clock τ) = τ := by
    dsimp only [clock, normalizedTime, physicalTime]
    field_simp [hRootScale.ne']
    ring
  have ha : normalizedTime rootScale origin r = a := hClock a
  have hb : normalizedTime rootScale origin s = b := hClock b
  have hWidthEq : rootScale ^ 2 * (s - r) = b - a := by
    rw [← ha, ← hb]
    dsimp only [normalizedTime]
    ring
  have hWidth : rootScale ^ 2 * (s - r) ≤ duration := hWidthEq.trans_le hDurationActual
  have hMono := physicalTime_monotone rootScale origin
  have hStage := hFind (hMono hLeft) hrs (hMono hRight) hWidth
  rw [ha, hb] at hStage
  have hError := hDebit hRootScale ENNReal.toReal_nonneg hBudgetActual hWidth
  apply hStage cell e center corner he hCenter hFrame
    (by simpa only [hcutoff] using hRadius) (by simpa only [hcutoff] using hCell) Φ hΦ
    (by simpa only [hcutoff] using hAmpActual)
  simpa only [hcutoff] using hError.trans hHalf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5300000 in
/-- Read the earlier parent for the selected cutoff receiver. -/
theorem exists_registered_parent_of_owned_smoothDyadicHigh_halfCharge
    (χ : Space → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) (m : ℕ) (hm : 0 < m) :
    ∃ C ≥ (0 : ℝ), ∀ {ν c D amp δ duration budget : ℝ},
      0 < ν → 0 < c → 0 ≤ D → 0 ≤ amp → 0 < δ → 0 < duration → 0 ≤ budget →
      ∃ Lphase ≥ (0 : ℝ), ∃ Lanchor > (0 : ℝ),
      ∀ {T reset horizon level floor M R origin a b F radius : ℝ}
        {u₀ : Space → Space} {u : Velocity} {π : Pressure},
      ∀ (hu : SolvesOn (before T) ν u₀ u π), reset ∈ Ico 0 T → horizon < T →
      0 < level → 0 < M → 1 ≤ R → floor ≤ M / 16 →
      cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level →
      ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → a < b → b - a ≤ duration → 0 ≤ F →
      let rootScale := (scale : ℝ)
      let clock := physicalTime rootScale origin
      let r := clock a
      let s := clock b
      reset ≤ r → s ≤ horizon →
      level ≤ rootScale * ((δ / 4) / (2 * (1 + C * amp) * duration)) →
      ∀ (Jinput Jhigh : Finset ℤ) (E : Finset WaveVector), (0 : WaveVector) ∉ E →
      (∀ n ∉ E, periodicDyadicOutputMultiplier Jinput n = 0 ∧ periodicDyadicOutputMultiplier Jhigh n = 0) →
      (∀ n, (periodicDyadicOutputMultiplier Jinput n).re ≠ 0 →
        M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) →
      let J : Fin 3 → Finset ℤ := ![Jinput, Jinput, Jhigh]
      let p := periodicSmoothConvectionMultipliers J
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) →
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        c * rootScale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * rootScale) →
      ∀ (cell : Space) (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
      ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc a b) → ContinuousOn center (Icc a b) →
      (∀ τ ∈ Icc a b, ‖(e τ).toContinuousLinearMap‖ ≤ F ∧ LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
      (∀ y ∈ tsupport χ, ‖y‖ ≤ radius) →
      (∀ τ ∈ Icc a b, tsupport χ ⊆ affinePosition rootScale (center τ) (e τ) ⁻¹'
        {x : Space | ∀ j, x j ∈ Ioc (corner τ j) (corner τ j + 1)}) →
      ∀ (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ Icc a b) →
      let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
      (∀ τ ∈ Icc a b, Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ amp) →
      let v (τ : ℝ) (n : WaveVector) := periodicDyadicOutputMultiplier Jinput n • velocityFourierCoeff
        (fun x => u (x, clock τ)) n
      let out (τ : ℝ) := affineHighOutputReceiver rootScale (e τ) (center τ) (θ τ)
      let work (τ : ℝ) := (periodicConvectionWork E (v τ) (v τ)
        (fun n => periodicDyadicOutputMultiplier Jhigh n • lerayMode n (out τ n))).re
      ∃ S : Finset GridPhase,
      let A (i : Fin 3) := periodicConvectionActiveGridLabels (p i) S
      let Z (τ : ℝ) := A 2 \ periodicReceiverRootFarLabels rootScale (F * radius) Lanchor (center τ) (A 2)
      let H (j : Bool) (τ : ℝ) := (Z τ).biUnion
        (fun z => periodicDiscreteConvectionInputCollar Lphase z (if j then A 1 else A 0))
      ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ (periodicConvectionGridOwnershipInputs (A 0 ∪ A 1)).card ∧
        (rootScale * (dissipationMeasure T ν cell u (Ioc r s)).toReal ≤ budget →
        δ / 2 ≤ |∫ τ in Ioc a b, work τ| →
        ∃ τ ∈ Ioo a b, ∃ j : Bool, ∃ q ∈ Ioc reset (clock τ),
          let P := periodicConvectionGridOwnershipInputs (H j τ)
          (P, q) ∈ events ∧ AffineStrictParentAtLevel hu reset s level (P, q) ∧
            HeatInputVelocityParent u reset q (4 * R) level P) := by
  obtain ⟨C, hC, hPreassigned⟩ := exists_preassigned_parent_of_owned_smoothDyadicHigh_halfCharge χ hχ hχc m hm
  refine ⟨C, hC, ?_⟩
  intro ν c D amp δ duration budget hν hc hD hAmp hδ hDuration hBudget
  obtain ⟨Lphase, hLphase, Lanchor, hLanchor, hRegistry⟩ :=
    hPreassigned hν hc hD hAmp hδ hDuration hBudget
  refine ⟨Lphase, hLphase, Lanchor, hLanchor, ?_⟩
  intro T reset horizon level floor M R origin a b F radius u₀ u π hu hReset hHorizon hLevel hM hR hFloor
    hResetPower scale hScale hab hDurationActual hF rootScale clock r s hr hs hFrontier Jinput Jhigh E hE₀ hPad hSupport
    J p hBand hWindow cell e center corner he hCenter hFrame hRadius hCell Φ hΦ θ hAmpActual v out work
  obtain ⟨S, events, hEvents, hFind⟩ :=
    hRegistry (radius := radius) hu hReset hHorizon hLevel hM hR hFloor hResetPower scale hScale hab.le
      hF hr hs hFrontier Jinput Jhigh E hE₀ hPad hSupport hBand hWindow
  refine ⟨S, ?_⟩
  intro A Z H
  exact ⟨events, hEvents, hFind le_rfl hab le_rfl hDurationActual cell e center corner
    he hCenter hFrame hRadius hCell Φ hΦ hAmpActual⟩

/-- A fixed activity level meets the quarter-charge frontier at every
    sufficiently large root scale. -/
theorem exists_owned_smoothDyadicHigh_quarterCharge_frontier_scale {level C amp δ duration : ℝ}
    (hC : 0 ≤ C) (hAmp : 0 ≤ amp) (hδ : 0 < δ) (hDuration : 0 < duration) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
      level ≤ scale * ((δ / 4) / (2 * (1 + C * amp) * duration)) := by
  let rate := (δ / 4) / (2 * (1 + C * amp) * duration)
  have hRate : 0 < rate := by dsimp only [rate]; positivity
  refine ⟨max 1 (level / rate), le_max_left _ _, fun scale hScale => ?_⟩
  have hLevel := (div_le_iff₀ hRate).mp ((le_max_right (1 : ℝ) (level / rate)).trans hScale)
  exact hLevel

end NavierStokes
