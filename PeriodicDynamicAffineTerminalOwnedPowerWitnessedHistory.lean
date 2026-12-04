import PeriodicDynamicAffineOwnedPowerStage
import PeriodicDynamicAffineHighLowStageHorizon
import PeriodicDynamicAffineStageHistory
import PeriodicAffineScaledBoundReduction
import PeriodicReceiverTerminalPaddedDissipation
import PeriodicReceiverEnergyDissipationSup
import PeriodicFiniteRegistrySupremum
import PeriodicRecurrentResetThreshold

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxHeartbeats 10000000 in
/-- The terminal crossing retains its finite saturation history and its
    interval-localized parent witnesses, gradient-energy payments, and common test-energy bound. -/
theorem exists_recurrent_dynamicAffine_terminal_ownedPowerWitnessed_history
    {duration θ testRadius frameBound testNorm d C terminal budget : ℝ}
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hrreg : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ frameBound) (hR : 0 ≤ testRadius) (hL : 0 ≤ testNorm) (hd : 0 < d)
    (hterminal : 0 < terminal) (hC : 2 ≤ C) (hbudget : 0 ≤ budget)
    (m : ℕ) (hm : 0 < m) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ s < T, ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧
      ∀ (scaleUnit : ℝˣ), Λ ≤ (scaleUnit : ℝ) →
      let a : ℝ := scaleUnit
      let M := a ^ θ
      let cutoff := C * a * Real.sqrt a
      let bound := 1 + 2 * Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d / 2 ∧
      ∀ (B floor charge detector testConstant aboveTestConstant b payment : ℝ)
        (seeds : Finset WaveVector)
        (exit : RecurrentBlockBandExit hu r s a B floor charge detector testConstant aboveTestConstant seeds)
        (regs : exit.RegeneratedInputRegistries b payment) (basePoint : Space),
      terminal ≤ a * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n →
      heatInputFloor a / 4 ≤ floor →
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ highEvents : Register,
      (∀ x ∈ highEvents, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor a ≤ frequencyMagnitude n) ∧
      ∀ (ret : RegeneratedRetest regs basePoint) (allowance : ℝ), 0 < allowance →
      ∀ (chart : FloorTaylorChart r s a⁻¹),
      ∃ L : ℝ, ∃ hL : (ret.addSourceEvents highEvents).width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ), ∃ N : ℕ,
      N₀ ≤ N ∧ (ret.addSourceEvents highEvents).taylorCutoff ≤ N ∧
      ∃ τ > (0 : ℝ),
      ∃ queue : FlexibleFloorWorkRegistries hu r s M a⁻¹ τ N,
      ∃ split : FlexibleFloorWorkSplitRegistry queue,
      let wide := ((ret.addSourceEvents highEvents).addSourceEvents split.expandedEvents).widenReceiverTraces L hL
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
      let cells := periodicTransitionLabels L N₀
      let hit (active : Register) (i : CellLabel) (q : ℝ) :=
        let run := (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
          (wide.zero_notMem_receiverSignedSection N) u r L
        |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
        (∀ t ∈ Icc r q, ∀ j : CellLabel,
          (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskEnergy u t +
            ν * (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskDissipation u r t ≤
            (3 * terminal / 16) / a)
      ∀ (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scaleUnit r) (Icc 0 duration) (Icc 0 s) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scaleUnit r t))) (a⁻¹ ^ 2) center frame (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(frame t).toContinuousLinearMap‖ ≤ frameBound ∧
          ‖(frame t).symm.toContinuousLinearMap‖ ≤ frameBound) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (frame t).toLinearEquiv.toLinearMap = 1) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Register → ι → ℝ → Space → Space),
        (∀ active i, i ∈ labels → MovingAffineTestGeometry duration testRadius testNorm frame (Ψ active i)) →
        (∀ active i, i ∈ labels → MovingAffineIntegratedEnergy duration frameBound testRadius budget (Ψ active i)) →
      ∀ initial ⊆ wide.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
        split.DynamicSignedHistory wide chart A hA S hS cells hit (heatInputFloor a) initial final ∧
        split.DynamicWitnessedHistory wide chart A hA S hS cells hit (heatInputFloor a)
          (fun active q x => DynamicAffineOwnedPowerWitness (origin := r) (M := M) (duration := duration)
            (floor := heatInputFloor a) (q := q) (d := d) (bound := bound) (level := level)
            (cutoff := cutoff) hu scaleUnit center frame modes J labels Ψ highEvents active x) initial final ∧
        (∀ i : CellLabel, terminal / 4 ≤ a *
          (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) i).maskEnergy u s) ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
          (∀ j : CellLabel,
            a * (sSup ((fun t =>
                (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j).maskEnergy u t)
                  '' Icc r q) +
              ν * (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j).maskDissipation u r q)
                ≤ 3 * terminal / 8) ∧
          (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
            |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
              final part t| ≤ τ) ∧
          (∀ t ∈ Icc r q,
            ∑ j ∈ periodicTransitionLabels L N,
              (|queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                  final none t| +
               |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                  final (some FloorChartContribution.affine) t| +
               |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                  final (some FloorChartContribution.exterior) t|) ≤ allowance) ∧
          (∑ j ∈ periodicTransitionLabels L N,
            (sSup ((fun t => |queue.work chart
                (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                final none t|) '' Icc r q) +
             sSup ((fun t => |queue.work chart
                (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                final (some FloorChartContribution.affine) t|) '' Icc r q) +
             sSup ((fun t => |queue.work chart
                (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                final (some FloorChartContribution.exterior) t|) '' Icc r q)) ≤ allowance) ∧
          (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q →
            split.SideResolved (heatInputFloor a) final x q) ∧
          DynamicAffineOwnedPowerCoverage (origin := r) (M := M) (duration := duration)
            (floor := heatInputFloor a) (q := q) (d := d) (bound := bound) (level := level)
            (cutoff := cutoff) (C := C) (budget := budget) hu scaleUnit center frame modes J labels Ψ highEvents final := by
  classical
  have hmean0 : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  obtain ⟨level, hlevel, Λ₀, hΛ₀, hprefix⟩ := exists_recurrent_dynamicAffine_ownedPowerWitnessed_stage_history
    (hu := hu) hν hmean0 hrreg hduration hθ₁ hθ₂ hE hR hL hd hC hbudget
  let Λ := max Λ₀ (hu.recurrentResetThreshold hrreg terminal)
  have hΛ : 1 ≤ Λ := hΛ₀.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro s hs
  obtain ⟨modes, hmodes, hstage⟩ := hprefix s hs
  refine ⟨modes, hmodes, ?_⟩
  intro scaleUnit hscale a M cutoff bound
  have hscale₀ : Λ₀ ≤ (scaleUnit : ℝ) := (le_max_left _ _).trans hscale
  have hroot : hu.recurrentResetThreshold hrreg terminal ≤ a := (le_max_right _ _).trans hscale
  obtain ⟨henergy, hstage'⟩ := hstage scaleUnit hscale₀
  refine ⟨henergy, ?_⟩
  intro B floor charge detector testConstant aboveTestConstant b payment seeds exit regs basePoint hseed hfloor
  have hreset := hu.recurrent_reset_energy_of_large_root hrreg hterminal hroot hfloor
  have hr := hrreg.1
  obtain ⟨J, highEvents, hhighFloor, hparents⟩ :=
    hstage' B floor charge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
  refine ⟨J, highEvents, hhighFloor, ?_⟩
  intro ret allowance hallowance chart
  let ret' := ret.addSourceEvents highEvents
  obtain ⟨L, hL, N₀, σ, hσ, hcrossStage⟩ :=
    ret'.exists_receiverTerminal_paddedDissipation_stage hν hu₀ hmean hr hs hterminal hseed hreset m hm
  obtain ⟨N, hN₀, hNold, hMN⟩ := ret'.exists_receiver_cutoff N₀ M
  let τ := finiteRegistryTolerance (periodicTransitionLabels L N) allowance
  have hτ : 0 < τ := finiteRegistryTolerance_pos _ hallowance
  have hrs := exit.time_mem.1.trans exit.time_mem.2
  have hscale' : 0 < a := zero_lt_one.trans_le exit.scale_ge_one
  have hM : 1 ≤ M := Real.one_le_rpow (hΛ.trans hscale) (by linarith)
  have hH : 0 < heatInputFloor a := by dsimp only [heatInputFloor]; positivity
  obtain ⟨queue⟩ := exists_flexibleFloorWorkRegistries hu hν.le hr hrs hs (zero_le_one.trans hM)
    (inv_nonneg.mpr hscale'.le) hτ N
  obtain ⟨split⟩ := queue.exists_splitRegistry hr hs
  let wide := (ret'.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  obtain ⟨A, hA, S, hS, hcross⟩ := hcrossStage N hN₀ split.expandedEvents
  let cells := periodicTransitionLabels L N₀
  let hit (active : Register) (i : CellLabel) (q : ℝ) :=
    let run := (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
      (wide.zero_notMem_receiverSignedSection N) u r L
    |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
      (∀ t ∈ Icc r q, ∀ j : CellLabel,
        (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskEnergy u t +
          ν * (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskDissipation u r t ≤
          (3 * terminal / 16) / a)
  have hsource : highEvents ⊆ wide.sourceEvents := by
    intro x hx
    change x ∈ (ret.sourceEvents ∪ highEvents) ∪ split.expandedEvents
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hw : wide.addSourceEvents highEvents = wide := by
    unfold addSourceEvents
    rw [Finset.union_eq_left.mpr hsource]
  have hfind (active : Register) (hactive : active ⊆ wide.events ∪ split.expandedEvents) :
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q := (hcross active hactive).2
  refine ⟨L, hL, N₀, σ, hσ, N, hN₀, hNold, τ, hτ, queue, split, A, hA, S, hS, ?_⟩
  intro cells' hit' center frame hclock hflow hframe hdet ι labels Ψ hgeometry htestEnergy initial hinit
  have hparents' := hparents center frame hclock hflow hframe hdet ι labels Ψ hgeometry htestEnergy wide N a⁻¹ τ
    queue split chart A hA S hS cells hit (heatInputFloor a) hH hτ
  rw [hw] at hparents'
  obtain ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hgood⟩ :=
    hparents' hfind initial hinit
  have hblock (j : CellLabel) :
      a * (sSup ((fun t =>
          (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j).maskEnergy u t)
            '' Icc r q) +
        ν * (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j).maskDissipation u r q)
          ≤ 3 * terminal / 8 := by
    let test := wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j
    have hprefix : ∀ t ∈ Icc r q, test.maskEnergy u t + ν * test.maskDissipation u r t ≤
        (3 * terminal / 16) / a := fun t ht => hhit.2.2 t ht j
    have hbound := test.sup_energy_add_dissipation_le u hν.le hq.1.le hprefix
    calc
      _ ≤ a * (2 * ((3 * terminal / 16) / a)) := mul_le_mul_of_nonneg_left hbound hscale'.le
      _ = 3 * terminal / 8 := by field_simp [hscale'.ne']; ring
  have hsum (t : ℝ) (ht : t ∈ Icc r q) :
      ∑ j ∈ periodicTransitionLabels L N,
        (|queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
            final none t| +
         |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
            final (some FloorChartContribution.affine) t| +
         |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
            final (some FloorChartContribution.exterior) t|) ≤ allowance := by
    apply finiteRegistry_sum_three_work_le (periodicTransitionLabels L N) hallowance
    intro j hj
    exact ⟨hwork j hj none t ht, hwork j hj (some .affine) t ht, hwork j hj (some .exterior) t ht⟩
  have hsup : ∑ j ∈ periodicTransitionLabels L N,
      (sSup ((fun t => |queue.work chart
          (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
          final none t|) '' Icc r q) +
       sSup ((fun t => |queue.work chart
          (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
          final (some FloorChartContribution.affine) t|) '' Icc r q) +
       sSup ((fun t => |queue.work chart
          (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
          final (some FloorChartContribution.exterior) t|) '' Icc r q)) ≤ allowance := by
    apply finiteRegistry_sum_three_sup_le (periodicTransitionLabels L N) hallowance (Icc r q)
      ⟨r, le_rfl, hq.1.le⟩
    intro j hj t ht
    exact ⟨hwork j hj none t ht, hwork j hj (some .affine) t ht, hwork j hj (some .exterior) t ht⟩
  exact ⟨final, hinitFinal, hfinal, hhistory.toSignedHistory, hhistory, (hcross final hfinal).1, i, hi, q, hq, hhit, hblock, hwork, hsum, hsup, hside, hgood⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
