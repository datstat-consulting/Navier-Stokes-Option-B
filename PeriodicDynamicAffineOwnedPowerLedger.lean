import PeriodicDynamicAffineOwnedPowerStage
import PeriodicDynamicWitnessLedger

open Filter MeasureTheory Set

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s root B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
variable {ret : RegeneratedRetest regs basePoint} {N : ℕ} {M radius τ : ℝ}

/-- Every bounded affine parent inserted by a witnessed power-cutoff
    history remains in the final hull with its triggering interval and evidence. -/
theorem FlexibleFloorWorkSplitRegistry.DynamicWitnessedHistory.ownedPowerAffineRecords_retained
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    {split : FlexibleFloorWorkSplitRegistry queue} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {H : ℝ}
    {ι : Type*} {duration inputFloor d bound level cutoff : ℝ}
    (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (modes : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (labels : Finset ι) (Ψ : Register → ι → ℝ → Space → Space) (events : Register)
    {initial final : Register}
    (h : split.DynamicWitnessedHistory ret chart A hA S hS cells hit H
      (fun active q x => DynamicAffineOwnedPowerWitness (origin := r) (M := M) (duration := duration)
        (floor := inputFloor) (q := q) (d := d) (bound := bound) (level := level) (cutoff := cutoff)
        hu scale center frame modes J labels Ψ events active x) initial final) :
    let reason (active : Register) (q : ℝ) (x : FloorTaylorEvent) :=
      DynamicAffineOwnedPowerWitness (origin := r) (M := M) (duration := duration)
        (floor := inputFloor) (q := q) (d := d) (bound := bound) (level := level) (cutoff := cutoff)
        hu scale center frame modes J labels Ψ events active x
    ∃ history : List Register,
      (initial :: history).IsChain (split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason) ∧
      (∀ stage ∈ initial :: history, stage ⊆ final) ∧
      ∀ active next, next ∈ initial :: history →
        split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason active next →
        ∃ closed : Register, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit closed i q ∧ active ⊆ closed ∧
          ∃ x ∈ events, x ∉ closed ∧ r < x.2 ∧ x.2 < q ∧ x ∈ final ∧ reason closed q x ∧
            (∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * cutoff) ∧
            next = insert x closed := by
  intro reason
  obtain ⟨history, hchain, hretained, hrecords⟩ := h.records_retained
  refine ⟨history, hchain, hretained, ?_⟩
  intro active next hnext hstep
  obtain ⟨closed, i, hi, q, hq, hhit, hsub, x, _, hfresh, htime, hreason, hfinal, heq⟩ :=
    hrecords active next hnext hstep
  have hinfo : x ∈ events ∧ r < x.2 ∧
      ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * cutoff := by
    obtain ⟨j, hj, t₀, ht₀, t₁, ht₁, htt, htq, hcross, P, hP, hmass, second, Q, hQP, hQmass, hx, hxQ, hparent, hfreq⟩ := hreason
    exact ⟨hx, hparent.2.1.1, hfreq⟩
  exact ⟨closed, i, hi, q, hq, hhit, hsub, x, hinfo.1, hfresh, hinfo.2.1, htime.2, hfinal, hreason,
    hinfo.2.2, heq⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
