import PeriodicAugmentedTerminalFloorQueue
import PeriodicReceiverPaddedTotalWorkCrossing
import PeriodicReceiverPaddedTotalSourceRegistry

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 7600000 in
/-- The actual finite chart and side-record queue can stop on its total
    signed work. On that same final prefix the low-floor allowance yields
    an earlier heat hit or identifies the charged high or transport cell. -/
theorem exists_augmentedTerminal_totalWorkQueue
    {T ν r ledger payment terminal : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hrLedger : r ≤ ledger) (hledger : ledger < T)
    (hpayment : 0 < payment) (hterminal : 0 < terminal) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b τ : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (m : ℕ),
      0 < m → s < T → Λ ≤ scale → heatInputFloor scale / 4 ≤ floor → 0 < τ →
      terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n →
      scale * highVelocityEnergy (fun x => u (x, r)) (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8 →
      let M := min floor (heatInputFloor scale / 4) / 2
      let η := (M ^ 6)⁻¹
      ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ N : ℕ,
      ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ τ N,
      ∃ split : FlexibleFloorWorkSplitRegistry queue,
        let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
        let cells := periodicTransitionLabels L N₀
        let sourceTolerance := finiteRegistryTolerance cells (terminal / (128 * scale))
        ∃ high : RetainedAboveFloorRegistry hu r s M sourceTolerance N,
        ∃ transport : RetainedFloorTransportRegistry hu r s sourceTolerance N,
        ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        let test (active : Register) := wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active)
        let hit (active : Register) (_ : CellLabel) (q : ℝ) :=
          let run := (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
            (wide.zero_notMem_receiverSignedSection N) u r L
          let total (t : ℝ) := scale * ∑ i ∈ cells, |run i t|
          total q = terminal / 64 ∧ (∀ t ∈ Ico r q, total t < terminal / 64) ∧
          ∀ t ∈ Icc r q, ∀ i, (test active i).maskEnergy u t + ν * (test active i).maskDissipation u r t ≤
            (3 * terminal / 16) / scale
        ∀ (chart : FloorTaylorChart r s scale⁻¹) (initial : Register), initial ⊆ ret.events →
          ∃ history : List Register,
            let final := (initial :: history).getLast (by simp)
            (initial :: history).IsChain (split.SignedInserts wide chart A hA S hS cells hit (heatInputFloor scale)) ∧
            (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ wide.events ∪ split.expandedEvents) ∧
            history.length ≤ (wide.events ∪ split.expandedEvents).card - initial.card ∧
            (∀ i, terminal / 4 ≤ scale * (test final i).maskEnergy u s) ∧
            ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
              (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
                |queue.work chart (test final j) final part t| ≤ τ) ∧
              (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved (heatInputFloor scale) final x q) ∧
              (((∀ t ∈ Icc r q, periodicFloorReceiverEnergy M u t ≤ η ^ 2) ∧
                ∃ j ∈ cells,
                  (test final j).AboveFloorCrossing hu M r q sourceTolerance high.bound high.frontier
                    high.input_gap high.packets high.records ∨
                  (test final j).FloorTransportCrossing hu M r q sourceTolerance transport.bound transport.gap
                    transport.frontier transport.packets transport.records) ∨
              ∃ t ∈ Ioo ledger q, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
                (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧
                let a := ownershipHeatWindowStart ν 1 (Real.sqrt M * η) (Real.sqrt M * η) M r t
                ledger < a ∧ hu.HasFloorReceiverHeatPackets M η r t ∧
                  (payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨
                    hu.HasFloorReceiverQueueParent M η r t payment wide.shells)) := by
  classical
  have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  obtain ⟨Λ₀, hΛ₀, hclass⟩ := exists_widened_totalSource_classification hu hν hmean₀ hr hrLedger hledger hpayment hterminal
  refine ⟨Λ₀, hΛ₀, ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b τ seeds e regs basePoint
    ret m hm hs hΛ hfloor hτ hseed hreset M η
  have hMpos : 0 < M := by
    dsimp only [M]
    rw [min_eq_right hfloor]
    unfold heatInputFloor
    have := zero_lt_one.trans_le e.scale_ge_one
    positivity
  have hH : 0 < heatInputFloor scale := by
    unfold heatInputFloor
    have := zero_lt_one.trans_le e.scale_ge_one
    positivity
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  obtain ⟨L, hL, N₀, hstage⟩ :=
    ret.exists_receiverTerminal_paddedTotalWorkCrossing_stage hν hu₀ hmean hr hs hterminal hseed hreset m hm
  obtain ⟨N, hN₀, _, _⟩ := ret.exists_receiver_cutoff N₀ M
  obtain ⟨queue⟩ := exists_flexibleFloorWorkRegistries hu hν.le hr hrs hs hMpos.le (inv_nonneg.mpr hscale.le) hτ N
  obtain ⟨split⟩ := queue.exists_splitRegistry hr hs
  let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  let cells := periodicTransitionLabels L N₀
  obtain ⟨high, transport, hroute⟩ := hclass wide N cells hs hΛ hfloor
  obtain ⟨A, hA, S, hS, hcross⟩ := hstage N hN₀ split.expandedEvents
  refine ⟨L, hL, N₀, N, queue, split, high, transport, A, hA, S, hS, ?_⟩
  intro test hit chart initial hinit
  let i₀ : CellLabel := (false, 0, 0, 0)
  have hi₀ : i₀ ∈ cells := by
    dsimp only [cells, periodicTransitionLabels, i₀]
    have hz := zero_mem_waveBox ⌈L * periodicDyadicScale (N₀ : ℤ)⌉₊
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hz, Finset.mem_product.mpr ⟨hz, hz⟩⟩⟩
  have hfind (active : Register) (ha : active ⊆ wide.events ∪ split.expandedEvents) :
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q := by
    obtain ⟨q, hq, hrun⟩ := (hcross active ha).2
    exact ⟨i₀, hi₀, q, hq, hrun⟩
  have hinit' : initial ⊆ wide.events ∪ split.expandedEvents :=
    (hinit.trans (ret.events_subset_addSourceEvents split.expandedEvents)).trans Finset.subset_union_left
  obtain ⟨history, hchain, hvalid, _, hlength, i, hi, q, hq, hhit, hwork, hside⟩ :=
    split.exists_signed_saturation (ret := wide) chart A hA S hS cells hit (heatInputFloor scale)
      hr hs hH hMpos hτ hfind initial hinit'
  let final := (initial :: history).getLast (by simp)
  have hfinal : final ⊆ wide.events ∪ split.expandedEvents := (hvalid final (List.getLast_mem (by simp))).2
  have hclassified := hroute split.expandedEvents final hA (S final) (hS final) hq hhit.1
  exact ⟨history, hchain, hvalid, hlength, (hcross final hfinal).1, i, hi, q, hq, hhit, hwork, hside, hclassified⟩

#print axioms exists_augmentedTerminal_totalWorkQueue

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
