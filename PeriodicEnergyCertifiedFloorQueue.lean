import PeriodicFlexibleReceiverEnergy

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
/-- Fix the energy section first, then construct and saturate its Taylor
    queue on the expanded hull. Every mask in the queue obeys the signed
    prefix energy estimate. -/
theorem exists_energyCertified_floorQueue (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N : ℕ, ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ σ > (0 : ℝ),
    ∀ {M τ : ℝ}, 0 ≤ M → 0 < τ →
    ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ τ N,
      let wide := (ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL
      ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        (∀ active t, t ∈ Icc r s →
          (∀ i ∈ periodicTransitionLabels L N,
            |(wide.receiverSignedStage queue.contactEvents active A hA N (S active) (hS active)).run
              (wide.zero_notMem_receiverSignedSection N) u r L i t| ≤ σ) →
          ∀ i : CellLabel, (wide.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) i).maskEnergy u t ≤
            terminal / scale) ∧
        (∀ x ∈ queue.contactEvents,
          x ∈ wide.admittedHeatEvents ∨
            ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) ∧
        (∀ (chart : FloorTaylorChart r s scale⁻¹) (initial : Register), initial ⊆ ret.events →
          ∀ {q : ℝ}, q ∈ Ioc r s → ∃ history : List Register,
            let final := (initial :: history).getLast (by simp)
            (initial :: history).IsChain (queue.ReceiverInserts wide chart A hA S hS q) ∧
            (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ initial ∪ queue.contactEvents ∧
              active ⊆ wide.events ∪ queue.contactEvents) ∧
            (∀ active ∈ initial :: history, active ⊆ final) ∧
            history.length ≤ (initial ∪ queue.contactEvents).card - initial.card ∧
            ∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
              |queue.work chart (wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) j)
                final part t| ≤ τ) := by
  classical
  obtain ⟨L, hL, N, A, hA, σ, hσ, hstage⟩ :=
    ret.exists_flexibleReceiver_prefixEnergy_stage hν hu₀ hmean hr hs hterminal hreset m hm
  refine ⟨L, hL, N, A, hA, σ, hσ, ?_⟩
  intro M τ hM hτ
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  obtain ⟨queue⟩ := exists_flexibleFloorWorkRegistries hu hν.le hr hrs hs hM (inv_nonneg.mpr hscale.le) hτ N
  let wide := (ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL
  obtain ⟨S, hS, hcap⟩ := hstage queue.contactEvents
  refine ⟨queue, S, hS, hcap, ?_, ?_⟩
  · intro x hx
    exact ret.addSourceEvents_admitted_or_below queue.contactEvents hx
  · intro chart initial hinit q hq
    have hinit' : initial ⊆ wide.events ∪ queue.contactEvents :=
      (hinit.trans (ret.events_subset_addSourceEvents queue.contactEvents)).trans Finset.subset_union_left
    exact queue.exists_receiver_saturation (ret := wide) chart A hA S hS initial hinit' hq hτ

/-- The retained input cutoff covers every band introduced by a
    low-frequency queue whose contact inputs fit below that cutoff. -/
theorem FlexibleFloorWorkRegistries.contact_band_subset_retainedInput
    (ret : RegeneratedRetest regs basePoint) {M radius τ : ℝ} {N : ℕ}
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
    {L : ℝ} (hL : ret.width ≤ L) (hN : ret.taylorCutoff ≤ N)
    (hM : 8 * M ≤ periodicDyadicScale (N : ℤ))
    {k : ℤ} (hk : k ∈ ((ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL).shells) :
    periodicDyadicBandModes k ⊆ retainedRegistryInputModes N
      (((ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL).receiverSignedSection N) := by
  have hbound : ∀ x ∈ queue.contactEvents, ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * M :=
    fun _ hx _ hn => queue.contactEvents_frequency_le hx hn
  have hM' : 2 * (4 * M) ≤ periodicDyadicScale (N : ℤ) := by linarith only [hM]
  exact ret.band_subset_addSourceEvents_retainedInput queue.contactEvents hbound hN hM' hk

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
