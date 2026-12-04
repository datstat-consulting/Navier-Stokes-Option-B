import PeriodicReceiverTerminalPaddedCrossing
import PeriodicReceiverSignedFloorSaturation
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
/-- Recompute the first signed crossing after every Taylor insertion and
    saturate only its preceding prefix, while retaining the terminal detector. -/
theorem exists_causalTerminal_floorQueue (ret : RegeneratedRetest regs basePoint)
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
        let cells := periodicTransitionLabels L N₀
        let hit (active : Register) (i : CellLabel) (q : ℝ) :=
          let run := (wide.receiverSignedStage queue.contactEvents active A hA N (S active) (hS active)).run
            (wide.zero_notMem_receiverSignedSection N) u r L
          |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
          (∀ t ∈ Icc r q, ∀ j : CellLabel,
            (wide.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) j).maskEnergy u t ≤
              (3 * terminal / 16) / scale)
        (∀ k ∈ wide.shells, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N (wide.receiverSignedSection N)) ∧
        (∀ x ∈ queue.contactEvents, x ∈ wide.admittedHeatEvents ∨
          ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) ∧
        (∀ (chart : FloorTaylorChart r s scale⁻¹) (initial : Register), initial ⊆ ret.events →
          ∃ history : List Register,
            let final := (initial :: history).getLast (by simp)
            (initial :: history).IsChain (queue.ReceiverSignedInserts wide chart A hA S hS cells hit) ∧
            (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ wide.events ∪ queue.contactEvents) ∧
            (∀ active ∈ initial :: history, active ⊆ final) ∧
            history.length ≤ (wide.events ∪ queue.contactEvents).card - initial.card ∧
            (∀ i : CellLabel, terminal / 4 ≤ scale *
              (wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) i).maskEnergy u s) ∧
            ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
              ∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
                |queue.work chart (wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) j)
                  final part t| ≤ τ) := by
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
  let cells := periodicTransitionLabels L N₀
  let hit (active : Register) (i : CellLabel) (q : ℝ) :=
    let run := (wide.receiverSignedStage queue.contactEvents active A hA N (S active) (hS active)).run
      (wide.zero_notMem_receiverSignedSection N) u r L
    |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
    (∀ t ∈ Icc r q, ∀ j : CellLabel,
      (wide.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) j).maskEnergy u t ≤
        (3 * terminal / 16) / scale)
  have hfind (active : Register) (ha : active ⊆ wide.events ∪ queue.contactEvents) :
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q := (hcross active ha).2
  refine ⟨N, hN₀, hNold, hMN, queue, A, hA, S, hS, ?_, ?_, ?_⟩
  · intro k hk
    exact queue.contact_band_subset_retainedInput ret hL hNold hMN hk
  · intro x hx
    exact ret.addSourceEvents_admitted_or_below queue.contactEvents hx
  · intro chart initial hinit
    have hinit' : initial ⊆ wide.events ∪ queue.contactEvents :=
      (hinit.trans (ret.events_subset_addSourceEvents queue.contactEvents)).trans Finset.subset_union_left
    obtain ⟨history, hchain, hvalid, hretained, hlength, hdone⟩ :=
      queue.exists_receiver_signed_saturation (ret := wide) chart A hA S hS cells hit hfind initial hinit' hτ
    let final := (initial :: history).getLast (by simp)
    have hfinal : final ⊆ wide.events ∪ queue.contactEvents :=
      (hvalid final (List.getLast_mem (by simp))).2
    exact ⟨history, hchain, hvalid, hretained, hlength, (hcross final hfinal).1, hdone⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
