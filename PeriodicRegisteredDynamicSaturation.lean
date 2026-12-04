import PeriodicRegisteredStrictParents
import PeriodicDynamicWitnessedHistory
import PeriodicCoreStrictReceiver

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A registered charged bundle witnesses a strict parent before the
    receiver hit when each pair has an above-floor input. -/
def RegisteredWindowParentWitness {T ν reset rootScale d level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (events : Finset FloorTaylorEvent) (q : ℝ) (x : FloorTaylorEvent) : Prop :=
  x.2 ∈ Ico reset q ∧
  ∃ start finish : ℝ, reset ≤ start ∧ start < finish ∧ finish ≤ q ∧
  ∃ packets : Finset OwnershipInteractionPacketIndex,
    (∀ j ∈ packets, j.2 ∈ J) ∧
    (∀ j ∈ packets,
      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.1 ∨
      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.2) ∧
    d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
  ∃ second : Bool, ∃ P ⊆ packets,
    d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish P ∧
    x ∈ events ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
      AffineStrictParentAtLevel hu reset finish level x

def RegisteredWindowParentCoverage {T ν reset rootScale d level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent) (q : ℝ) : Prop :=
  ∀ x ∈ events, RegisteredWindowParentWitness (reset := reset) (rootScale := rootScale) (d := d)
    (level := level) hu J events q x → x ∈ active

namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxHeartbeats 12000000 in
/-- Dynamic saturation retains a strict active parent for each registered
    charged window whose packet pairs contain an above-floor input. -/
theorem exists_recurrent_registered_chargedWindow_stage_history
    {d : ℝ} (hν : 0 < ν) (hrreg : r ∈ Ico 0 T) (hd : 0 < d) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ s < T,
    ∀ J : Finset OwnershipSpatialSourceIndex,
    ∃ events : Register,
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ (B floor charge detector testConstant aboveTestConstant b payment : ℝ)
      (seeds : Finset WaveVector)
      (exit : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
      (regs : exit.RegeneratedInputRegistries b payment) (basePoint : Space),
    ∀ (ret : RegeneratedRetest regs basePoint) (N : ℕ) (M radius τ : ℝ), 0 < M →
      let wide := ret.addSourceEvents events
      ∀ (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
        (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius),
      ∀ (A : ℝ) (hA : 0 ≤ A) (shells : Register → Finset ℕ) (hshells : ∀ active, shells active ⊆ Finset.range N),
      ∀ (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ),
        0 < H → 0 < τ →
        (∀ active ⊆ wide.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q) →
      ∀ initial ⊆ wide.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
        split.DynamicWitnessedHistory wide chart A hA shells hshells cells hit H
          (fun _ q x => RegisteredWindowParentWitness (reset := r) (rootScale := scale)
            (d := d) (level := level) hu J events q x) initial final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        RegisteredWindowParentCoverage (reset := r) (rootScale := scale) (d := d)
          (level := level) hu J events final q ∧
        ∀ start finish : ℝ, r ≤ start → start < finish → finish ≤ q →
        ∀ packets : Finset OwnershipInteractionPacketIndex,
          (∀ j ∈ packets, j.2 ∈ J) →
          (∀ j ∈ packets, ownershipInputPacketAboveFloor (heatInputFloor scale) j.2.1 ∨
            ownershipInputPacketAboveFloor (heatInputFloor scale) j.2.2) →
          d ^ 2 ≤ affineBundleChargeSq hu start finish packets →
          ∃ second : Bool, ∃ P ⊆ packets,
            d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish P ∧
            ∃ x ∈ events, x ∈ final ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
              AffineStrictParentAtLevel hu r finish level x := by
  classical
  obtain ⟨level, hlevel, Λ, hΛ, hparents⟩ := hu.exists_uniform_strict_registered_packet_parents hν hrreg hd
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale s hs J
  obtain ⟨events, hevents, hparent⟩ := hparents scale hscale s hs J
  refine ⟨events, hevents, ?_⟩
  intro B floor charge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
    ret N M radius τ hM wide queue split chart A hA shells hshells cells hit H hH hτ hfind initial hinit
  let all := wide.events ∪ split.expandedEvents
  let reason (_active : Register) (q : ℝ) (x : FloorTaylorEvent) :=
    RegisteredWindowParentWitness (reset := r) (rootScale := scale) (d := d) (level := level) hu J events q x
  let good (active : Register) (q : ℝ) :=
    RegisteredWindowParentCoverage (reset := r) (rootScale := scale) (d := d) (level := level) hu J events active q
  have hadmitted : events ⊆ wide.events := (ret.coreStrictParents_admitted events hevents).2.1
  have hresolve (active : Register) (_hactive : active ⊆ all) (q : ℝ) (_hq : q ∈ Ioo r s) :
      good active q ∨ ∃ x ∈ wide.events, x ∉ active ∧ x.2 ∈ Ico r q ∧ reason active q x := by
    by_cases hdone : good active q
    · exact Or.inl hdone
    · right
      change ¬ (∀ x ∈ events, RegisteredWindowParentWitness (reset := r) (rootScale := scale)
        (d := d) (level := level) hu J events q x → x ∈ active) at hdone
      push_neg at hdone
      obtain ⟨x, hx, hwitness, hfresh⟩ := hdone
      exact ⟨x, hadmitted hx, hfresh, hwitness.1, hwitness⟩
  obtain ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hgood⟩ :=
    split.exists_dynamic_signed_saturation_with_witnesses (ret := wide) chart A hA shells hshells cells hit H
      hrreg.1 hs hH hM hτ hfind good reason hresolve initial hinit
  refine ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hgood, ?_⟩
  intro start finish hstart hstartFinish hfinish packets hlabels hhigh hmass
  have hfinishS : finish ≤ s := hfinish.trans hq.2.le
  obtain ⟨second, P, hsub, _, hcharge, x, hx, hxP, hstrict⟩ :=
    hparent start finish hstart hstartFinish hfinishS packets hlabels hhigh hmass
  have hwitness : reason final q x := by
    refine ⟨⟨hstrict.2.1.1.le, hstrict.2.1.2.trans_le hfinish⟩,
      start, finish, hstart, hstartFinish, hfinish, packets, hlabels, hhigh, hmass,
      second, P, hsub, hcharge, hx, hxP, hstrict⟩
  exact ⟨second, P, hsub, hcharge, x, hx, hgood x hx hwitness, hxP, hstrict⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
