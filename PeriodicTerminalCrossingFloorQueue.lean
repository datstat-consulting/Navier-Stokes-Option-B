import PeriodicReceiverTerminalPaddedCrossing
import PeriodicPaddedEnergyFloorQueue

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxHeartbeats 5000000 in
/-- Saturate the chart queue over the whole block, then take the terminal
    detector's first signed crossing on the resulting static hull. -/
theorem exists_terminalCrossing_floorQueue (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ),
    ∀ {M τ : ℝ}, 0 ≤ M → 0 < τ → ∃ N : ℕ,
    N₀ ≤ N ∧ ret.taylorCutoff ≤ N ∧ 8 * M ≤ periodicDyadicScale (N : ℤ) ∧
    ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ τ N,
      let wide := (ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        (∀ k ∈ wide.shells, periodicDyadicBandModes k ⊆
          retainedRegistryInputModes N (wide.receiverSignedSection N)) ∧
        (∀ x ∈ queue.contactEvents,
          x ∈ wide.admittedHeatEvents ∨
            ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) ∧
        (∀ (chart : FloorTaylorChart r s scale⁻¹) (initial : Register), initial ⊆ ret.events →
          ∃ history : List Register,
            let final := (initial :: history).getLast (by simp)
            (initial :: history).IsChain (queue.ReceiverInserts wide chart A hA S hS s) ∧
            (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ initial ∪ queue.contactEvents ∧
              active ⊆ wide.events ∪ queue.contactEvents) ∧
            (∀ active ∈ initial :: history, active ⊆ final) ∧
            history.length ≤ (initial ∪ queue.contactEvents).card - initial.card ∧
            (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r s,
              |queue.work chart (wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) j)
                final part t| ≤ τ) ∧
            (∀ i : CellLabel, terminal / 4 ≤ scale *
              (wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) i).maskEnergy u s) ∧
            ∃ i ∈ periodicTransitionLabels L N₀, ∃ q ∈ Ioo r s,
              |(wide.receiverSignedStage queue.contactEvents final A hA N (S final) (hS final)).run
                (wide.zero_notMem_receiverSignedSection N) u r L i q| = σ ∧
              (∀ j ∈ periodicTransitionLabels L N₀, ∀ t ∈ Ico r q,
                |(wide.receiverSignedStage queue.contactEvents final A hA N (S final) (hS final)).run
                  (wide.zero_notMem_receiverSignedSection N) u r L j t| < σ) ∧
              (∀ t ∈ Icc r q, ∀ j : CellLabel,
                (wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) j).maskEnergy u t ≤
                  (3 * terminal / 16) / scale)) := by
  classical
  obtain ⟨L, hL, N₀, σ, hσ, hstage⟩ :=
    ret.exists_receiverTerminal_paddedCrossing_stage hν hu₀ hmean hr hs hterminal hseed hreset m hm
  refine ⟨L, hL, N₀, σ, hσ, ?_⟩
  intro M τ hM hτ
  obtain ⟨N, hN₀, hNold, hMN⟩ := ret.exists_receiver_cutoff N₀ M
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  obtain ⟨queue⟩ := exists_flexibleFloorWorkRegistries hu hν.le hr hrs hs hM (inv_nonneg.mpr hscale.le) hτ N
  let wide := (ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL
  obtain ⟨A, hA, S, hS, hcross⟩ := hstage N hN₀ queue.contactEvents
  refine ⟨N, hN₀, hNold, hMN, queue, A, hA, S, hS, ?_, ?_, ?_⟩
  · intro k hk
    exact queue.contact_band_subset_retainedInput ret hL hNold hMN hk
  · intro x hx
    exact ret.addSourceEvents_admitted_or_below queue.contactEvents hx
  · intro chart initial hinit
    have hinit' : initial ⊆ wide.events ∪ queue.contactEvents :=
      (hinit.trans (ret.events_subset_addSourceEvents queue.contactEvents)).trans Finset.subset_union_left
    obtain ⟨history, hchain, hvalid, hretained, hlength, hwork⟩ :=
      queue.exists_receiver_saturation (ret := wide) chart A hA S hS initial hinit' ⟨hrs, le_rfl⟩ hτ
    let final := (initial :: history).getLast (by simp)
    have hfinal : final ⊆ wide.events ∪ queue.contactEvents :=
      (hvalid final (List.getLast_mem (by simp))).2.2
    exact ⟨history, hchain, hvalid, hretained, hlength, hwork, hcross final hfinal⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
