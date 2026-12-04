import PeriodicReceiverFloorWorkSaturation

open Filter MeasureTheory Set
open scoped InnerProductSpace

set_option maxHeartbeats 3000000

namespace NavierStokes

/-- The second heat cutoff has one finite work registry for all restarted
    charts and all changing receiver masks of the fixed recurrent block. -/
theorem SolvesOn.exists_secondHeat_receiver_floor_saturation
    {T ν r terminalRadius ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : r ∈ Ico 0 T) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint) {τ : ℝ},
      s < T → Λ ≤ scale → 0 < τ →
      LowFrequencyTaylorBounds u T (4 * RecurrentBlockBandExit.heatInputFloor scale) scale terminalRadius ε ∧
      ∃ queue : ret.FloorWorkRegistries (4 * RecurrentBlockBandExit.heatInputFloor scale) scale⁻¹ τ,
        ∀ (chart : FloorTaylorChart r s scale⁻¹) (A : ℝ) (hA : 0 ≤ A)
          (S : Finset FloorTaylorEvent → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.taylorCutoff)
          (initial : Finset FloorTaylorEvent), initial ⊆ ret.events →
        ∀ {q : ℝ}, q ∈ Ioc r s →
        ∃ history : List (Finset FloorTaylorEvent),
          let final := (initial :: history).getLast (by simp)
          (initial :: history).IsChain (queue.ReceiverInserts chart A hA S hS q) ∧
          (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ initial ∪ queue.events ∧
            active ⊆ ret.events ∪ queue.events) ∧
          (∀ active ∈ initial :: history, active ⊆ final) ∧
          history.length ≤ (initial ∪ queue.events).card - initial.card ∧
          ∀ j ∈ periodicTransitionLabels ret.width ret.taylorCutoff,
            ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
              |queue.work chart (ret.receiverCellTest queue.events final A hA (S final) (hS final) j) final part t| ≤ τ := by
  obtain ⟨Λ, hΛ, hbound⟩ := hu.exists_secondHeat_lowFrequencyTaylorBounds hν hr (radius := terminalRadius) hε
  refine ⟨Λ, hΛ, ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint ret τ hs hlarge hτ
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hM : 0 ≤ 4 * RecurrentBlockBandExit.heatInputFloor scale := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    positivity
  obtain ⟨queue⟩ := ret.exists_floorWorkRegistries hν hr.1 hs hM (inv_nonneg.mpr hscale.le) hτ
  refine ⟨hbound scale hlarge, queue, ?_⟩
  intro chart A hA S hS initial hinit q hq
  exact queue.exists_receiver_saturation chart A hA S hS initial (hinit.trans Finset.subset_union_left) hq hτ

end NavierStokes
