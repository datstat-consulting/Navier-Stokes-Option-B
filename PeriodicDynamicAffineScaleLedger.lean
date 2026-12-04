import PeriodicDynamicAffineFirstSideTest
import PeriodicDynamicAffineStrictWitnessLedger

open Filter MeasureTheory Set
open scoped Classical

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

/-- Every affine parent inserted by a witnessed history remains in its
    final hull and carries either the low-input velocity test or the
    charged second-input alternative. -/
theorem FlexibleFloorWorkSplitRegistry.DynamicWitnessedHistory.strictAffineRecords_scaleAlternative
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    {split : FlexibleFloorWorkSplitRegistry queue} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {H : ℝ}
    {ι : Type*} {duration inputFloor d bound level : ℝ}
    (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (modes : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (labels : Finset ι) (Ψ : Register → ι → ℝ → Space → Space) (events : Register)
    {initial final : Register} (hr : 0 ≤ r) (hs : s < T)
    (h : split.DynamicWitnessedHistory ret chart A hA S hS cells hit H
      (fun active q x => DynamicAffineStrictHighWitness (origin := r) (M := M) (duration := duration)
        (floor := inputFloor) (q := q) (d := d) (bound := bound) (level := level)
        hu scale center frame modes J labels Ψ events active x) initial final) :
    let reason (active : Register) (q : ℝ) (x : FloorTaylorEvent) :=
      DynamicAffineStrictHighWitness (origin := r) (M := M) (duration := duration)
        (floor := inputFloor) (q := q) (d := d) (bound := bound) (level := level)
        hu scale center frame modes J labels Ψ events active x
    ∃ history : List Register,
      (initial :: history).IsChain (split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason) ∧
      (∀ stage ∈ initial :: history, stage ⊆ final) ∧
      ∀ active next, next ∈ initial :: history →
        split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason active next →
        ∃ closed : Register, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit closed i q ∧ active ⊆ closed ∧
          ∃ x ∈ events, x ∉ closed ∧ r < x.2 ∧ x.2 < q ∧ x ∈ final ∧ reason closed q x ∧
            (HeatInputVelocityParent u r x.2 (max 1 M) level x.1 ∨
              ∃ t ∈ Icc 0 duration, ∃ Q : Finset OwnershipInteractionPacketIndex,
                ((d / 2) / (2 * bound)) ^ 2 / 2 ≤ affineBundleChargeSq hu r (physicalTime scale r t) Q ∧
                x.1 = Q.image (fun z => z.2.2) ∧
                ∀ z ∈ Q, (ownershipInputPacketModes z.2.2 ∩ modes).Nonempty) ∧
            next = insert x closed := by
  intro reason
  obtain ⟨history, hchain, hretained, hrecords⟩ :=
    h.strictAffineRecords_retained scale center frame modes J labels Ψ events
  refine ⟨history, hchain, hretained, ?_⟩
  intro active next hnext hstep
  obtain ⟨closed, i, hi, q, hq, hhit, hsub, x, hx, hfresh, hafter, hbefore, hfinal, hreason, heq⟩ :=
    hrecords active next hnext hstep
  exact ⟨closed, i, hi, q, hq, hhit, hsub, x, hx, hfresh, hafter, hbefore, hfinal, hreason,
    hreason.firstInput_velocityTest_or_secondInput hr (hq.2.trans hs), heq⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
