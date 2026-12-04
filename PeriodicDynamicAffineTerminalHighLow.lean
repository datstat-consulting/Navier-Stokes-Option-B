import PeriodicDynamicAffineHighLowStage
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

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {exit : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : exit.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxHeartbeats 10000000 in
/-- The retained terminal detector supplies the signed crossing at every
    dynamic affine saturation stage. A prescribed total allowance controls
    the three signed floor-work contributions over the finite cell registry.
    Each affine crossing has a high parent or a charged low-pair remainder. -/
theorem exists_recurrent_dynamicAffine_terminal_highLow
    {duration θ testRadius frameBound testNorm d terminal : ℝ}
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ frameBound) (hR : 0 ≤ testRadius) (hL : 0 ≤ testNorm) (hd : 0 < d)
    (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hroot : hu.recurrentResetThreshold
      ⟨hr, (exit.time_mem.1.trans exit.time_mem.2).trans hs⟩ terminal ≤ scale)
    (hfloor : heatInputFloor scale / 4 ≤ floor)
    (m : ℕ) (hm : 0 < m) :
    ∃ Λ ≥ (1 : ℝ), ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧
      ∀ (scaleUnit : ℝˣ), Λ ≤ (scaleUnit : ℝ) →
      let a : ℝ := scaleUnit
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d ∧
      ∀ origin : ℝ, r ≤ origin → ∃ bound > (0 : ℝ),
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events highEvents : Register,
      (∀ x ∈ highEvents, ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) ∧
      ∀ (ret : RegeneratedRetest regs basePoint) (allowance : ℝ), 0 < allowance →
      ∀ (chart : FloorTaylorChart r s scale⁻¹),
      ∃ L : ℝ, ∃ hL : (ret.addSourceEvents highEvents).width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ), ∃ N : ℕ,
      N₀ ≤ N ∧ (ret.addSourceEvents highEvents).taylorCutoff ≤ N ∧
      ∃ τ > (0 : ℝ),
      ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ τ N,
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
            (3 * terminal / 16) / scale)
      ∀ (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scaleUnit origin) (Icc 0 duration) (Icc 0 s) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scaleUnit origin t))) (a⁻¹ ^ 2) center frame (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(frame t).toContinuousLinearMap‖ ≤ frameBound ∧
          ‖(frame t).symm.toContinuousLinearMap‖ ≤ frameBound) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Register → ι → ℝ → Space → Space),
        (∀ active i, i ∈ labels → MovingAffineTestGeometry duration testRadius testNorm frame (Ψ active i)) →
      ∀ initial ⊆ wide.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
        (∀ i : CellLabel, terminal / 4 ≤ scale *
          (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) i).maskEnergy u s) ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
          (∀ j : CellLabel,
            scale * (sSup ((fun t =>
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
            split.SideResolved (heatInputFloor scale) final x q) ∧
          DynamicAffineHighLowCoverage (origin := origin) (M := M) (duration := duration)
            (floor := heatInputFloor scale) (q := q) (d := d) (bound := bound)
            hu scaleUnit center frame modes J labels Ψ events highEvents final := by
  classical
  have hrreg : r ∈ Ico 0 T := ⟨hr, (exit.time_mem.1.trans exit.time_mem.2).trans hs⟩
  have hreset := hu.recurrent_reset_energy_of_large_root hrreg hterminal hroot hfloor
  have hmean0 : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  obtain ⟨Λ, hΛ, modes, hmodes, hstage⟩ := exists_recurrent_dynamicAffine_highLow_stage
    (exit := exit) (regs := regs) (basePoint := basePoint) hν hmean0 hr hs hduration hθ₁ hθ₂ hE hR hL hd
  refine ⟨Λ, hΛ, modes, hmodes, ?_⟩
  intro scaleUnit hscale a M
  obtain ⟨henergy, hstage'⟩ := hstage scaleUnit hscale
  refine ⟨henergy, ?_⟩
  intro origin hrorigin
  obtain ⟨bound, hbound, J, events, highEvents, hfloor, hparents⟩ := hstage' origin hrorigin
  refine ⟨bound, hbound, J, events, highEvents, hfloor, ?_⟩
  intro ret allowance hallowance chart
  let ret' := ret.addSourceEvents highEvents
  obtain ⟨L, hL, N₀, σ, hσ, hcrossStage⟩ :=
    ret'.exists_receiverTerminal_paddedDissipation_stage hν hu₀ hmean hr hs hterminal hseed hreset m hm
  obtain ⟨N, hN₀, hNold, hMN⟩ := ret'.exists_receiver_cutoff N₀ M
  let τ := finiteRegistryTolerance (periodicTransitionLabels L N) allowance
  have hτ : 0 < τ := finiteRegistryTolerance_pos _ hallowance
  have hrs := exit.time_mem.1.trans exit.time_mem.2
  have hscale' : 0 < scale := zero_lt_one.trans_le exit.scale_ge_one
  have hM : 1 ≤ M := Real.one_le_rpow (hΛ.trans hscale) (by linarith)
  have hH : 0 < heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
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
          (3 * terminal / 16) / scale)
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
  intro cells' hit' center frame hclock hflow hframe ι labels Ψ hgeometry initial hinit
  have hparents' := hparents center frame hclock hflow hframe ι labels Ψ hgeometry wide N scale⁻¹ τ
    queue split chart A hA S hS cells hit (heatInputFloor scale) hH hτ
  rw [hw] at hparents'
  obtain ⟨final, hinitFinal, hfinal, i, hi, q, hq, hhit, hwork, hside, hgood⟩ :=
    hparents' hfind initial hinit
  have hblock (j : CellLabel) :
      scale * (sSup ((fun t =>
          (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j).maskEnergy u t)
            '' Icc r q) +
        ν * (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j).maskDissipation u r q)
          ≤ 3 * terminal / 8 := by
    let test := wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j
    have hprefix : ∀ t ∈ Icc r q, test.maskEnergy u t + ν * test.maskDissipation u r t ≤
        (3 * terminal / 16) / scale := fun t ht => hhit.2.2 t ht j
    have hbound := test.sup_energy_add_dissipation_le u hν.le hq.1.le hprefix
    calc
      _ ≤ scale * (2 * ((3 * terminal / 16) / scale)) := mul_le_mul_of_nonneg_left hbound hscale'.le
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
  exact ⟨final, hinitFinal, hfinal, (hcross final hfinal).1, i, hi, q, hq, hhit, hblock, hwork, hsum, hsup, hside, hgood⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
