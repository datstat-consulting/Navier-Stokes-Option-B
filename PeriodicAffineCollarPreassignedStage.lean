import PeriodicAffineCollarClock
import PeriodicAffineCollarBlockBudget
import PeriodicAffineOwnedQuarterChargeParent

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev coordinates := EuclideanSpace.equiv (Fin 3) ℝ

/-- The measured dissipation of the fixed block pays the collar debits
    for any admitted chart, including when its period cell has moved. -/
theorem AffineSampledCollarChart.isCharged_of_blockDissipation
    {T ν scale upperScale r s reset hit δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (d : AffineSampledCollarChart) (E : AffineSampledCollarSection) (χ : Space → ℝ)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T)
    (hUpper : 0 ≤ upperScale) (hScale : scale ≤ upperScale)
    (hLeft : r ≤ d.clock scale d.left) (hRight : d.clock scale d.right ≤ s)
    (hReset : reset ≤ d.clock scale d.left) (hOrder : d.left < d.right)
    (hHit : d.clock scale d.right ≤ hit)
    (hCharge : δ / 2 ≤ |∫ t in Ioc d.left d.right, d.highWork E u χ scale t|) :
    d.IsCharged E u χ T ν scale reset hit δ
      (upperScale * (dissipationMeasure T ν 0 u (Ioc r s)).toReal) := by
  have hClock : d.clock scale d.left ≤ d.clock scale d.right :=
    physicalTime_monotone scale d.origin hOrder.le
  refine ⟨hReset, hOrder, hHit, ?_, hCharge⟩
  rw [hu.dissipationMeasure_Ioc_eq_origin hν (hr.trans hLeft) hClock (hRight.trans_lt hs) d.cell]
  exact hu.normalized_owned_dissipation_le_block hν 0 hUpper hScale hLeft hRight

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5700000 in
/-- One sampled section and one finite event list provide the strict-parent
    callback for every charged owned chart inside a fixed regular block. -/
theorem exists_preassigned_sampledCollarStage_of_smoothHigh_halfCharge
    (χ : Space → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ) (m : ℕ) (hm : 0 < m) :
    ∃ C ≥ (0 : ℝ), ∀ {ν c D amp δ duration budget : ℝ},
      0 < ν → 0 < c → 0 ≤ D → 0 ≤ amp → 0 < δ → 0 < duration → 0 ≤ budget →
      ∀ {T reset horizon level floor M R origin left right frameBound radius : ℝ}
        {u₀ : Space → Space} {u : Velocity} {π : Pressure},
      ∀ (hu : SolvesOn (before T) ν u₀ u π), reset ∈ Ico 0 T → horizon < T →
      0 < level → 0 < M → 1 ≤ R → floor ≤ M / 16 →
      cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level →
      ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → left ≤ right → 0 ≤ frameBound →
      let a := (scale : ℝ)
      let clock := physicalTime a origin
      reset ≤ clock left → clock right ≤ horizon →
      level ≤ a * ((δ / 4) / (2 * (1 + C * amp) * duration)) →
      ∀ (Jinput Jhigh : Finset ℤ) (E : Finset WaveVector), (0 : WaveVector) ∉ E →
      (∀ n ∉ E, periodicDyadicOutputMultiplier Jinput n = 0 ∧ periodicDyadicOutputMultiplier Jhigh n = 0) →
      (∀ n, (periodicDyadicOutputMultiplier Jinput n).re ≠ 0 →
        M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) →
      let J : Fin 3 → Finset ℤ := ![Jinput, Jinput, Jhigh]
      let p := periodicSmoothConvectionMultipliers J
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) →
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        c * a ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * a) →
      ∃ sampled : AffineSampledCollarSection,
      sampled.modes = E ∧ sampled.inputBands = Jinput ∧ sampled.outputBands = Jhigh ∧
      ∃ events : Finset FloorTaylorEvent,
      events.card ≤ 2 ^ (periodicConvectionGridOwnershipInputs
        (periodicConvectionActiveGridLabels (p 0) sampled.samples ∪
          periodicConvectionActiveGridLabels (p 1) sampled.samples)).card ∧
      ∀ (d : AffineSampledCollarChart) (hit : ℝ),
      clock left ≤ d.clock a d.left → d.clock a d.right ≤ clock right →
      d.right - d.left ≤ duration →
      d.IsCharged sampled u χ T ν a reset hit δ budget →
      let d' := d.onClock a origin
      let I := Icc d'.left d'.right
      ∀ (corner : ℝ → Space),
      ContinuousOn (fun t => (d'.frame t).toContinuousLinearMap) I → ContinuousOn d'.center I →
      (∀ t ∈ I, ‖(d'.frame t).toContinuousLinearMap‖ ≤ frameBound ∧
        LinearMap.det (d'.frame t).toLinearEquiv.toLinearMap = 1) →
      (∀ y ∈ tsupport χ, ‖y‖ ≤ radius) →
      (∀ t ∈ I, tsupport χ ⊆ affinePosition a (d'.center t) (d'.frame t) ⁻¹'
        {x : Space | ∀ j, x j ∈ Ioc (corner t j) (corner t j + 1)}) →
      ContinuousOn d'.receiver (univ ×ˢ I) →
      (∀ t ∈ I, Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y,
        |d'.frame t (χ y • complexPacketRealVelocity (d'.receiver (coordinates.symm y, t))) i| ^ 2) ≤ amp) →
      ∃ x, d.ParentAt sampled hu events a reset level R x := by
  obtain ⟨C, hC, hUniform⟩ := exists_preassigned_parent_of_owned_smoothDyadicHigh_halfCharge χ hχ hχc m hm
  refine ⟨C, hC, ?_⟩
  intro ν c D amp δ duration budget hν hc hD hAmp hδ hDuration hBudget
  obtain ⟨Lphase, _, Lanchor, _, hRegister⟩ := hUniform hν hc hD hAmp hδ hDuration hBudget
  intro T reset horizon level floor M R origin left right frameBound radius u₀ u π hu hReset hHorizon
    hLevel hM hR hFloor hResetPower scale hScale hBlock hFrameBound a clock hr hs hFrontier
    Jinput Jhigh E hE₀ hPad hSupport J p hBand hOutput
  obtain ⟨samples, events, hCard, hFind⟩ :=
    hRegister (radius := radius) hu hReset hHorizon hLevel hM hR hFloor hResetPower scale hScale
      hBlock hFrameBound hr hs hFrontier Jinput Jhigh E hE₀ hPad hSupport hBand hOutput
  let sampled : AffineSampledCollarSection :=
    ⟨E, Jinput, Jhigh, samples, Lphase, Lanchor, frameBound * radius⟩
  refine ⟨sampled, rfl, rfl, rfl, events, hCard, ?_⟩
  intro d hit hLeft hRight hWidth hCharge d' I corner he hCenter hFrame hRadius hCell hReceiver hCap
  have hscale : a ≠ 0 := Units.ne_zero scale
  have hWidth' : d'.right - d'.left ≤ duration := (d.width_onClock a origin).trans_le hWidth
  have hInv (t : ℝ) : normalizedTime a origin (clock t) = t := by
    dsimp only [clock, normalizedTime, physicalTime]
    field_simp [hscale]
    ring
  obtain ⟨hLeft', hRight'⟩ := d.onClock_endpoints_in_block hscale origin (clock left) (clock right) hLeft hRight
  rw [hInv left] at hLeft'
  rw [hInv right] at hRight'
  have hCharged := (d.isCharged_onClock_iff hscale sampled u χ origin T ν reset hit δ budget).mpr hCharge
  obtain ⟨_, hOrder, _, hPay, hHalf⟩ := hCharged
  have hClock' : d'.clock a = clock := rfl
  rw [hClock'] at hPay
  have hFind' := hFind hLeft' hOrder hRight' hWidth' d'.cell d'.frame d'.center corner
    he hCenter hFrame hRadius hCell d'.receiver hReceiver hCap hPay hHalf
  obtain ⟨x, hx⟩ := d'.exists_parentAt_of_selected sampled events hFind'
  exact ⟨x, (d.parentAt_onClock_iff hscale sampled origin hu events reset level R x).mp hx⟩

end NavierStokes
