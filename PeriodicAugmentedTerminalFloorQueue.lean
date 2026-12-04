import PeriodicAugmentedFloorSaturation
import PeriodicReceiverTerminalPaddedCrossing
import PeriodicReceiverSourceExpansion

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

set_option maxHeartbeats 6000000 in
/-- Use one expanded hull for the signed retest, chart work and charged
    side sources. Above-floor side records are inserted; low sides keep
    their physical low-frequency velocity certificate. -/
theorem exists_augmentedTerminal_floorQueue (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ),
    ∀ {M τ : ℝ}, 0 < M → 0 < τ → ∃ N : ℕ,
    N₀ ≤ N ∧ ret.taylorCutoff ≤ N ∧ 8 * M ≤ periodicDyadicScale (N : ℤ) ∧
    ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ τ N,
    ∃ split : FlexibleFloorWorkSplitRegistry queue,
      let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        let cells := periodicTransitionLabels L N₀
        let hit (active : Register) (i : CellLabel) (q : ℝ) :=
          let run := (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
            (wide.zero_notMem_receiverSignedSection N) u r L
          |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
          (∀ t ∈ Icc r q, ∀ j : CellLabel,
            (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskEnergy u t ≤
              (3 * terminal / 16) / scale)
        (∀ k ∈ wide.shells, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N (wide.receiverSignedSection N)) ∧
        (∀ x ∈ split.contactEvents,
          (∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) → x ∈ wide.events) ∧
        (∀ (chart : FloorTaylorChart r s scale⁻¹) (initial : Register), initial ⊆ ret.events →
          ∃ history : List Register,
            let final := (initial :: history).getLast (by simp)
            (initial :: history).IsChain (split.SignedInserts wide chart A hA S hS cells hit (heatInputFloor scale)) ∧
            (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ wide.events ∪ split.expandedEvents) ∧
            (∀ active ∈ initial :: history, active ⊆ final) ∧
            history.length ≤ (wide.events ∪ split.expandedEvents).card - initial.card ∧
            (∀ i : CellLabel, terminal / 4 ≤ scale *
              (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) i).maskEnergy u s) ∧
            ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
              (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
                |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                  final part t| ≤ τ) ∧
              ∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q →
                split.SideResolved (heatInputFloor scale) final x q) := by
  classical
  obtain ⟨L, hL, N₀, σ, hσ, hstage⟩ :=
    ret.exists_receiverTerminal_paddedCrossing_stage hν hu₀ hmean hr hs hterminal hseed hreset m hm
  refine ⟨L, hL, N₀, σ, hσ, ?_⟩
  intro M τ hM hτ
  obtain ⟨N, hN₀, hNold, hMN⟩ := ret.exists_receiver_cutoff N₀ M
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  have hH : 0 < heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  obtain ⟨queue⟩ := exists_flexibleFloorWorkRegistries hu hν.le hr hrs hs hM.le (inv_nonneg.mpr hscale.le) hτ N
  obtain ⟨split⟩ := queue.exists_splitRegistry hr hs
  let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  obtain ⟨A, hA, S, hS, hcross⟩ := hstage N hN₀ split.expandedEvents
  let cells := periodicTransitionLabels L N₀
  let hit (active : Register) (i : CellLabel) (q : ℝ) :=
    let run := (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
      (wide.zero_notMem_receiverSignedSection N) u r L
    |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
    (∀ t ∈ Icc r q, ∀ j : CellLabel,
      (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskEnergy u t ≤
        (3 * terminal / 16) / scale)
  have hfind (active : Register) (ha : active ⊆ wide.events ∪ split.expandedEvents) :
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q := (hcross active ha).2
  obtain ⟨_, hclass, hKD, _⟩ := split.expandedHull ret hNold hMN
  refine ⟨N, hN₀, hNold, hMN, queue, split, A, hA, S, hS, hKD, ?_, ?_⟩
  · intro x hx hfloor
    rcases hclass x hx with hadmitted | ⟨n, hn, hlow⟩
    · exact Finset.mem_union_right _ hadmitted
    · exact (hlow.not_ge (hfloor n hn)).elim
  · intro chart initial hinit
    have hinit' : initial ⊆ wide.events ∪ split.expandedEvents :=
      (hinit.trans (ret.events_subset_addSourceEvents split.expandedEvents)).trans Finset.subset_union_left
    obtain ⟨history, hchain, hvalid, hretained, hlength, hdone⟩ :=
      split.exists_signed_saturation (ret := wide) chart A hA S hS cells hit (heatInputFloor scale)
        hr hs hH hM hτ hfind initial hinit'
    let final := (initial :: history).getLast (by simp)
    have hfinal : final ⊆ wide.events ∪ split.expandedEvents :=
      (hvalid final (List.getLast_mem (by simp))).2
    exact ⟨history, hchain, hvalid, hretained, hlength, (hcross final hfinal).1, hdone⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
