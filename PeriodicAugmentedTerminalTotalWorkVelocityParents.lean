import PeriodicAugmentedTerminalTotalWorkQueue
import PeriodicReceiverPaddedSourceVelocityParent

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 7600000 in
/-- Keep the final saturated total-work prefix and transpose any surviving
    high or transport test to its own registered physical velocity parent. -/
theorem exists_augmentedTerminal_totalWorkQueue_with_earlierParents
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
      0 < m → s < T → Λ ≤ scale → 8 * heatInputFloor scale ≤ floor → 0 < τ →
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
                  (∃ t ∈ Ioo r q, |(test final j).highInputWork hu M r t| = sourceTolerance ∧
                    (∀ v ∈ Ico r t, |(test final j).highInputWork hu M r v| < sourceTolerance) ∧
                    hu.HasRegisteredOneSidedVelocityParent r t high.input_gap (16 * heatInputFloor scale) floor
                      (4 * periodicDyadicScale (N : ℤ)) high.frontier
                      (ownershipRegistryInputLabels high.packets) high.records) ∨
                  (∃ t ∈ Ioo r q, |(test final j).floorTransportResidualWork M u r t| = sourceTolerance ∧
                    (∀ v ∈ Ico r t, |(test final j).floorTransportResidualWork M u r v| < sourceTolerance) ∧
                    hu.HasRegisteredOneSidedVelocityParent r t transport.gap (16 * heatInputFloor scale) floor
                      (4 * periodicDyadicScale (N : ℤ)) transport.frontier
                      (ownershipRegistryInputLabels transport.packets) transport.records)) ∨
              ∃ t ∈ Ioo ledger q, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
                (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧
                let a := ownershipHeatWindowStart ν 1 (Real.sqrt M * η) (Real.sqrt M * η) M r t
                ledger < a ∧ hu.HasFloorReceiverHeatPackets M η r t ∧
                  (payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨
                    hu.HasFloorReceiverQueueParent M η r t payment wide.shells)) := by
  classical
  obtain ⟨Λ, hΛ, hqueue⟩ :=
    exists_augmentedTerminal_totalWorkQueue hu hν hu₀ hmean hr hrLedger hledger hpayment hterminal
  refine ⟨Λ, hΛ, ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b τ seeds e regs basePoint
    ret m hm hs hscale hchart hτ hseed hreset M η
  have hH : 0 < heatInputFloor scale := by
    unfold heatInputFloor
    have := zero_lt_one.trans_le e.scale_ge_one
    positivity
  have hfloor : heatInputFloor scale / 4 ≤ floor := by linarith only [hchart, hH.le]
  have hM : 0 < M := by
    dsimp only [M]
    rw [min_eq_right hfloor]
    positivity
  obtain ⟨L, hL, N₀, N, queue, split, high, transport, A, hA, S, hS, hstage⟩ :=
    hqueue ret m hm hs hscale hfloor hτ hseed hreset
  refine ⟨L, hL, N₀, N, queue, split, high, transport, A, hA, S, hS, ?_⟩
  intro test hit chart initial hinit
  obtain ⟨history, hchain, hvalid, hlength, hterminalRetained, i, hi, q, hq, hhit, hwork, hside, hroute⟩ :=
    hstage chart initial hinit
  refine ⟨history, hchain, hvalid, hlength, hterminalRetained, i, hi, q, hq, hhit, hwork, hside, ?_⟩
  rcases hroute with ⟨hcap, j, hj, hhigh | htransport⟩ | hreceiver
  · exact Or.inl ⟨hcap, j, hj, Or.inl (hhigh.exists_registeredOneSidedVelocityParent (registry := high)
      hr hs hq.2.le hM hH hchart)⟩
  · exact Or.inl ⟨hcap, j, hj, Or.inr (htransport.exists_registeredOneSidedVelocityParent (registry := transport)
      hr hs hq.2.le hM hH hchart)⟩
  · exact Or.inr hreceiver

#print axioms exists_augmentedTerminal_totalWorkQueue_with_earlierParents

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
