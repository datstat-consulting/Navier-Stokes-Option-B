import PeriodicAffineOwnedPowerSource
import PeriodicDynamicAffineStrictWitnessedStage

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A strict parent whose charged bundle is measured on a selected
    subinterval of the original moving chart. -/
def AffineOwnedPowerParentData {T ν origin M floor d bound level cutoff : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (S : Finset WaveVector)
    (J : Finset OwnershipSpatialSourceIndex) (events : Finset FloorTaylorEvent)
    (t₀ t₁ : ℝ) (x : FloorTaylorEvent) : Prop :=
  ∃ P : Finset OwnershipInteractionPacketIndex,
    (∀ z ∈ P, z.2 ∈ J ∧
      (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ S.filter (fun k => frequencyMagnitude k < cutoff)).Nonempty ∧
      (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
    ((d / 2) / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin t₀) (physicalTime scale origin t₁) P ∧
  ∃ second : Bool, ∃ Q ⊆ P,
    ((d / 2) / (2 * bound)) ^ 2 / 2 ≤ affineBundleChargeSq hu (physicalTime scale origin t₀) (physicalTime scale origin t₁) Q ∧
    x ∈ events ∧ x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
    AffineStrictParentAtLevel hu origin (physicalTime scale origin t₁) level x ∧
    ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * cutoff

/-- Every charged subinterval is either paid on that interval or has
    its bounded strict parent in the active register. -/
def DynamicAffineOwnedPowerCoverage {ι : Type*} {T ν origin M duration floor q d bound level cutoff C budget : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex) (labels : Finset ι)
    (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space)
    (events active : Finset FloorTaylorEvent) : Prop :=
  ∀ i ∈ labels, ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
    physicalTime scale origin t₁ ≤ q →
    3 * d < |∫ z in t₀..t₁, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
    d ^ 2 * (C * Real.sqrt (scale : ℝ)) ≤ 2 * budget *
      ∫ z in Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁),
        (cellIntegral 0 (gradientSquared (fun x => u (x, z)))) ^ 2 ∨
      ∃ x ∈ events, x ∈ active ∧
        AffineOwnedPowerParentData (origin := origin) (M := M) (floor := floor) (d := d) (bound := bound) (level := level)
          (cutoff := cutoff) hu scale S J events t₀ t₁ x

/-- The charged subinterval and parent responsible for an insertion. -/
def DynamicAffineOwnedPowerWitness {ι : Type*} {T ν origin M duration floor q d bound level cutoff : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex) (labels : Finset ι)
    (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space)
    (events active : Finset FloorTaylorEvent) (x : FloorTaylorEvent) : Prop :=
  ∃ i ∈ labels, ∃ t₀ ∈ Icc 0 duration, ∃ t₁ ∈ Icc 0 duration, t₀ < t₁ ∧
    physicalTime scale origin t₁ ≤ q ∧
    3 * d < |∫ z in t₀..t₁, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| ∧
    AffineOwnedPowerParentData (origin := origin) (M := M) (floor := floor) (d := d) (bound := bound) (level := level)
      (cutoff := cutoff) hu scale S J events t₀ t₁ x

namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxHeartbeats 15000000 in
/-- Dynamic saturation covers every charged subinterval by a bounded
    parent or a gradient-energy payment on that subinterval. -/
theorem exists_recurrent_dynamicAffine_ownedPowerWitnessed_stage_history
    {duration θ R E L d C budget : ℝ}
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hrreg : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 < d) (hC : 2 ≤ C) (hbudget : 0 ≤ budget) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ s < T, ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧
      ∀ (scaleUnit : ℝˣ), Λ ≤ (scaleUnit : ℝ) →
      let a : ℝ := scaleUnit
      let M := a ^ θ
      let cutoff := C * a * Real.sqrt a
      let bound := 1 + 2 * Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d / 2 ∧
      ∀ (B floor charge detector testConstant aboveTestConstant b payment : ℝ)
        (seeds : Finset WaveVector)
        (exit : RecurrentBlockBandExit hu r s a B floor charge detector testConstant aboveTestConstant seeds)
        (regs : exit.RegeneratedInputRegistries b payment) (basePoint : Space),
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ highEvents : Register,
      (∀ x ∈ highEvents, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor a ≤ frequencyMagnitude n) ∧
      ∀ (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scaleUnit r) (Icc 0 duration) (Icc 0 s) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scaleUnit r t))) (a⁻¹ ^ 2) center frame (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(frame t).toContinuousLinearMap‖ ≤ E ∧ ‖(frame t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (frame t).toLinearEquiv.toLinearMap = 1) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Register → ι → ℝ → Space → Space),
        (∀ active i, i ∈ labels → MovingAffineTestGeometry duration R L frame (Ψ active i)) →
        (∀ active i, i ∈ labels → MovingAffineIntegratedEnergy duration E R budget (Ψ active i)) →
      ∀ (ret : RegeneratedRetest regs basePoint) (N : ℕ) (radius τ : ℝ),
      let wide := ret.addSourceEvents highEvents
      ∀ (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
        (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius),
      ∀ (A : ℝ) (hA : 0 ≤ A) (shells : Register → Finset ℕ) (hshells : ∀ active, shells active ⊆ Finset.range N),
      ∀ (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ),
        0 < H → 0 < τ →
        (∀ active ⊆ wide.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q) →
      ∀ initial ⊆ wide.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
        split.DynamicWitnessedHistory wide chart A hA shells hshells cells hit H
          (fun active q x => DynamicAffineOwnedPowerWitness (origin := r) (M := M) (duration := duration)
            (floor := heatInputFloor a) (q := q) (d := d) (bound := bound) (level := level)
            (cutoff := cutoff) hu scaleUnit center frame modes J labels Ψ highEvents active x) initial final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        DynamicAffineOwnedPowerCoverage (origin := r) (M := M) (duration := duration)
          (floor := heatInputFloor a) (q := q) (d := d) (bound := bound) (level := level)
          (cutoff := cutoff) (C := C) (budget := budget) hu scaleUnit center frame modes J labels Ψ highEvents final := by
  classical
  obtain ⟨level, hlevel, Λ, hΛ, hprefix⟩ :=
    hu.exists_uniform_affineOwnedSource_powerParent_or_payment hν hmean hrreg hduration
      hθ₁ hθ₂ hE hR hL hbudget hd hC
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro s hs
  obtain ⟨modes, hmodes, hstage⟩ := hprefix s hs
  refine ⟨modes, hmodes, ?_⟩
  intro scaleUnit hscale a M cutoff bound
  obtain ⟨hreset, J, highEvents, hevents, hparents⟩ := hstage scaleUnit hscale
  refine ⟨hreset, ?_⟩
  intro B floor charge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
  have hhighEvents : ∀ x ∈ highEvents, ∀ n ∈ ownershipInputClusterModes x.1,
      heatInputFloor a ≤ frequencyMagnitude n := fun x hx n hn => (hevents x hx).2 n hn
  refine ⟨J, highEvents, hevents, ?_⟩
  intro center frame hclock hflow hframe hdet ι labels Ψ hgeometry henergy ret N radius τ wide queue split chart
    A hA shells hshells cells hit H hH hτ hfind initial hinit
  let all := wide.events ∪ split.expandedEvents
  let good (active : Register) (q : ℝ) := DynamicAffineOwnedPowerCoverage
    (origin := r) (M := M) (duration := duration) (floor := heatInputFloor a)
    (q := q) (d := d) (bound := bound) (level := level) (cutoff := cutoff) (C := C) (budget := budget)
    hu scaleUnit center frame modes J labels Ψ highEvents active
  let reason (active : Register) (q : ℝ) (x : FloorTaylorEvent) := DynamicAffineOwnedPowerWitness
    (origin := r) (M := M) (duration := duration) (floor := heatInputFloor a)
    (q := q) (d := d) (bound := bound) (level := level) (cutoff := cutoff)
    hu scaleUnit center frame modes J labels Ψ highEvents active x
  have hM : 0 < M := Real.rpow_pos_of_pos (zero_lt_one.trans_le (hΛ.trans hscale)) _
  have hhighAdmitted : highEvents ⊆ wide.events := by
    intro x hx
    rcases ret.addSourceEvents_admitted_or_below highEvents hx with hadmitted | ⟨n, hn, hbelow⟩
    · exact Finset.mem_union_right _ hadmitted
    · exact (hbelow.not_ge (hhighEvents x hx n hn)).elim
  have hresolve (active : Register) (_hactive : active ⊆ all) (q : ℝ) (_hq : q ∈ Ioo r s) :
      good active q ∨ ∃ x ∈ wide.events, x ∉ active ∧ x.2 ∈ Ico r q ∧ reason active q x := by
    by_cases hdone : good active q
    · exact Or.inl hdone
    · right
      change ¬ DynamicAffineOwnedPowerCoverage (origin := r) (M := M) (duration := duration)
        (floor := heatInputFloor a) (q := q) (d := d) (bound := bound) (level := level)
        (cutoff := cutoff) (C := C) (budget := budget) hu scaleUnit center frame modes J labels Ψ highEvents active at hdone
      unfold DynamicAffineOwnedPowerCoverage at hdone
      obtain ⟨i, hi⟩ := not_forall.mp hdone
      obtain ⟨hi, hi'⟩ := Classical.not_imp.mp hi
      obtain ⟨t₀, ht₀⟩ := not_forall.mp hi'
      obtain ⟨ht₀, ht₀'⟩ := Classical.not_imp.mp ht₀
      obtain ⟨t₁, ht₁⟩ := not_forall.mp ht₀'
      obtain ⟨ht₁, ht₁'⟩ := Classical.not_imp.mp ht₁
      obtain ⟨htt, htt'⟩ := Classical.not_imp.mp ht₁'
      obtain ⟨htime, ht''⟩ := Classical.not_imp.mp htt'
      obtain ⟨hbad, hnot⟩ := Classical.not_imp.mp ht''
      rcases hparents center frame (Ψ active i) hclock hflow hframe hdet
          (hgeometry active i hi) (henergy active i hi) t₀ ht₀ t₁ ht₁ htt hbad with hpay | hparent
      · exact (hnot (Or.inl hpay)).elim
      · obtain ⟨P, hP, hmass, second, Q, hQP, hQmass, x, hx, hxQ, hparent, hfreq⟩ := hparent
        have hdata : AffineOwnedPowerParentData (origin := r) (M := M) (floor := heatInputFloor a) (d := d) (bound := bound)
            (level := level) (cutoff := cutoff) hu scaleUnit modes J highEvents t₀ t₁ x :=
          ⟨P, hP, hmass, second, Q, hQP, hQmass, hx, hxQ, hparent, hfreq⟩
        by_cases hxactive : x ∈ active
        · exact (hnot (Or.inr ⟨x, hx, hxactive, hdata⟩)).elim
        · refine ⟨x, hhighAdmitted hx, hxactive,
            ⟨hparent.2.1.1.le, hparent.2.1.2.trans_le htime⟩, ?_⟩
          exact ⟨i, hi, t₀, ht₀, t₁, ht₁, htt, htime, hbad, hdata⟩
  exact split.exists_dynamic_signed_saturation_with_witnesses (ret := wide) chart A hA shells hshells cells hit H
    hrreg.1 hs hH hM hτ hfind good reason hresolve initial hinit

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
