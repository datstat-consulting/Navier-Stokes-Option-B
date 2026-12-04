import PeriodicCoreStrictReceiver
import PeriodicDynamicWitnessedHistory

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Evidence that a charged core window selected this preassigned strict
    parent before the current receiver hit. -/
def CoreChargedWindowParentWitness {T ν reset scale ρ d level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (events : Finset FloorTaylorEvent)
    (q : ℝ) (x : FloorTaylorEvent) : Prop :=
  x.2 ∈ Ico reset q ∧
  ∃ (origin : ℝ) (O : Finset WaveVector) (finish : ℝ), finish ≤ q ∧
    (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) ∧
  ∃ w ∈ Ioo (normalizedTime scale origin reset) (normalizedTime scale origin finish),
  ∃ packets : Finset OwnershipInteractionPacketIndex,
    (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
      (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
    d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) finish packets ∧
  ∃ second : Bool, ∃ P ⊆ packets,
    d ^ 2 / 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) finish P ∧
    x ∈ events ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
      AffineStrictParentAtLevel hu reset finish level x

/-- Every witnessed core parent before the current hit is active. -/
def CoreChargedWindowParentCoverage {T ν reset scale ρ d level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent) (q : ℝ) : Prop :=
  ∀ x ∈ events, CoreChargedWindowParentWitness (reset := reset) (scale := scale) (ρ := ρ) (d := d)
    (level := level) hu J events q x → x ∈ active

namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxHeartbeats 12000000 in
/-- Saturation retains a witnessed strict parent for every charged core
    window ending before the selected receiver hit. -/
theorem exists_recurrent_core_chargedWindow_stage_history
    {ρ d : ℝ} (hν : 0 < ν) (hrreg : r ∈ Ico 0 T) (hρ : 0 < ρ) (hd : 0 < d) :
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
          (fun _ q x => CoreChargedWindowParentWitness (reset := r) (scale := scale) (ρ := ρ)
            (d := d) (level := level) hu J events q x) initial final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        CoreChargedWindowParentCoverage (reset := r) (scale := scale) (ρ := ρ) (d := d)
          (level := level) hu J events final q ∧
        ∀ (origin : ℝ) (O : Finset WaveVector) (finish : ℝ), finish ≤ q →
          (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) →
        ∀ w ∈ Ioo (normalizedTime scale origin r) (normalizedTime scale origin finish),
        ∀ packets : Finset OwnershipInteractionPacketIndex,
          (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
            (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) →
          d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) finish packets →
          ∃ second : Bool, ∃ P ⊆ packets,
            d ^ 2 / 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) finish P ∧
            ∃ x ∈ events, x ∈ final ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
              AffineStrictParentAtLevel hu r finish level x := by
  classical
  obtain ⟨level, hlevel, Λ₁, hΛ₁, hparents⟩ := hu.exists_uniform_strict_core_packet_parents hν hrreg hd
  obtain ⟨Λ₂, hΛ₂, hfloor⟩ := exists_core_above_heatInputFloor hρ
  let Λ := max Λ₁ Λ₂
  have hΛ : 1 ≤ Λ := hΛ₁.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale s hs J
  have hscale₁ : Λ₁ ≤ scale := (le_max_left _ _).trans hscale
  have hscale₂ : Λ₂ ≤ scale := (le_max_right _ _).trans hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans hscale)
  obtain ⟨events, hevents, hparent⟩ := hparents scale hscale₁ s hs J
  refine ⟨events, hevents, ?_⟩
  intro B floor charge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
    ret N M radius τ hM wide queue split chart A hA shells hshells cells hit H hH hτ hfind initial hinit
  let all := wide.events ∪ split.expandedEvents
  let reason (_active : Register) (q : ℝ) (x : FloorTaylorEvent) :=
    CoreChargedWindowParentWitness (reset := r) (scale := scale) (ρ := ρ) (d := d)
      (level := level) hu J events q x
  let good (active : Register) (q : ℝ) :=
    CoreChargedWindowParentCoverage (reset := r) (scale := scale) (ρ := ρ) (d := d)
      (level := level) hu J events active q
  have hadmitted : events ⊆ wide.events := (ret.coreStrictParents_admitted events hevents).2.1
  have hresolve (active : Register) (_hactive : active ⊆ all) (q : ℝ) (_hq : q ∈ Ioo r s) :
      good active q ∨ ∃ x ∈ wide.events, x ∉ active ∧ x.2 ∈ Ico r q ∧ reason active q x := by
    by_cases hdone : good active q
    · exact Or.inl hdone
    · right
      change ¬ (∀ x ∈ events, CoreChargedWindowParentWitness (reset := r) (scale := scale) (ρ := ρ)
        (d := d) (level := level) hu J events q x → x ∈ active) at hdone
      push_neg at hdone
      obtain ⟨x, hx, hwitness, hfresh⟩ := hdone
      exact ⟨x, hadmitted hx, hfresh, hwitness.1, hwitness⟩
  obtain ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hgood⟩ :=
    split.exists_dynamic_signed_saturation_with_witnesses (ret := wide) chart A hA shells hshells cells hit H
      hrreg.1 hs hH hM hτ hfind good reason hresolve initial hinit
  refine ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hgood, ?_⟩
  intro origin O finish hfinish hlo w hw packets hlabels hmass
  have hfinishS : finish ≤ s := hfinish.trans hq.2.le
  obtain ⟨second, P, hsub, _, hcharge, x, hx, hxP, hstrict⟩ :=
    hparent scale origin ρ hscale₀ hρ (hfloor scale hscale₂) O hlo finish hfinishS w hw packets hlabels hmass
  have hwitness : reason final q x := by
    refine ⟨⟨hstrict.2.1.1.le, hstrict.2.1.2.trans_le hfinish⟩, origin, O, finish, hfinish, hlo,
      w, hw, packets, hlabels, hmass, second, P, hsub, hcharge, hx, hxP, hstrict⟩
  exact ⟨second, P, hsub, hcharge, x, hx, hgood x hx hwitness, hxP, hstrict⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
