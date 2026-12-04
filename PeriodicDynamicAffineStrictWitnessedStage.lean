import PeriodicAffineUniformStrictSourceParents
import PeriodicDynamicAffineChargedWitnessedStage

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Every source crossing carries a charged subbundle whose preassigned
    above-floor parent is active. -/
def DynamicAffineStrictHighCoverage {ι : Type*} {T ν origin M duration floor q d bound level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space)
    (events active : Finset FloorTaylorEvent) : Prop :=
  ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q →
    2 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ P, z.2 ∈ J ∧
        (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
        (ownershipInputPacketModes z.2.2 ∩ S).Nonempty ∧
        (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
      ((d / 2) / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) P ∧
    ∃ second : Bool, ∃ Q ⊆ P,
      ((d / 2) / (2 * bound)) ^ 2 / 2 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) Q ∧
      ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
        AffineStrictParentAtLevel hu origin (physicalTime scale origin t) level x ∧ x ∈ active

/-- The source crossing and charged subbundle that select one parent. -/
def DynamicAffineStrictHighWitness {ι : Type*} {T ν origin M duration floor q d bound level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space)
    (events active : Finset FloorTaylorEvent) (x : FloorTaylorEvent) : Prop :=
  ∃ i ∈ labels, ∃ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q ∧
    2 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| ∧
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ P, z.2 ∈ J ∧
        (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
        (ownershipInputPacketModes z.2.2 ∩ S).Nonempty ∧
        (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
      ((d / 2) / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) P ∧
    ∃ second : Bool, ∃ Q ⊆ P,
      ((d / 2) / (2 * bound)) ^ 2 / 2 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) Q ∧
      x ∈ events ∧ x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
        AffineStrictParentAtLevel hu origin (physicalTime scale origin t) level x

namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxHeartbeats 9000000 in
/-- The signed saturation history retains charged active above-floor
    parents with the root threshold fixed before the regular prefix. -/
theorem exists_recurrent_dynamicAffine_strictWitnessed_stage_history
    {duration θ R E L d budget : ℝ}
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hrreg : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 < d) (hbudget : 0 ≤ budget) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ s < T, ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧
      ∀ (scaleUnit : ℝˣ), Λ ≤ (scaleUnit : ℝ) →
      let a : ℝ := scaleUnit
      let M := a ^ θ
      let bound := 1 + 2 * Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d ∧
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
          (fun active q x => DynamicAffineStrictHighWitness (origin := r) (M := M) (duration := duration)
            (floor := heatInputFloor a) (q := q) (d := d) (bound := bound) (level := level)
            hu scaleUnit center frame modes J labels Ψ highEvents active x) initial final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        DynamicAffineStrictHighCoverage (origin := r) (M := M) (duration := duration)
          (floor := heatInputFloor a) (q := q) (d := d) (bound := bound) (level := level)
          hu scaleUnit center frame modes J labels Ψ highEvents final := by
  classical
  obtain ⟨level, hlevel, Λ, hΛ, hprefix⟩ := hu.exists_uniform_affineSource_strictHighParents hν hmean hrreg hduration
    hθ₁ hθ₂ hE hR hL hbudget hd
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro s hs
  obtain ⟨modes, hmodes, hstage⟩ := hprefix s hs
  refine ⟨modes, hmodes, ?_⟩
  intro scaleUnit hscale a M bound
  obtain ⟨hreset, J, highEvents, hevents, hparents⟩ := hstage scaleUnit hscale
  refine ⟨hreset, ?_⟩
  intro B floor charge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
  have hhighEvents : ∀ x ∈ highEvents, ∀ n ∈ ownershipInputClusterModes x.1,
      heatInputFloor a ≤ frequencyMagnitude n := fun x hx n hn => (hevents x hx).2 n hn
  refine ⟨J, highEvents, hevents, ?_⟩
  intro center frame hclock hflow hframe hdet ι labels Ψ hgeometry henergy ret N radius τ wide queue split chart
    A hA shells hshells cells hit H hH hτ hfind initial hinit
  let all := wide.events ∪ split.expandedEvents
  let good (active : Register) (q : ℝ) := DynamicAffineStrictHighCoverage
    (origin := r) (M := M) (duration := duration) (floor := heatInputFloor a)
    (q := q) (d := d) (bound := bound) (level := level) hu scaleUnit center frame modes J labels Ψ highEvents active
  let reason (active : Register) (q : ℝ) (x : FloorTaylorEvent) := DynamicAffineStrictHighWitness
    (origin := r) (M := M) (duration := duration) (floor := heatInputFloor a)
    (q := q) (d := d) (bound := bound) (level := level) hu scaleUnit center frame modes J labels Ψ highEvents active x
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
      change ¬ DynamicAffineStrictHighCoverage (origin := r) (M := M) (duration := duration)
        (floor := heatInputFloor a) (q := q) (d := d) (bound := bound) (level := level)
        hu scaleUnit center frame modes J labels Ψ highEvents active at hdone
      unfold DynamicAffineStrictHighCoverage at hdone
      obtain ⟨i, hi⟩ := not_forall.mp hdone
      obtain ⟨hi, hi'⟩ := Classical.not_imp.mp hi
      obtain ⟨t, ht⟩ := not_forall.mp hi'
      obtain ⟨ht, ht'⟩ := Classical.not_imp.mp ht
      obtain ⟨htime, ht''⟩ := Classical.not_imp.mp ht'
      obtain ⟨hbad, hnot⟩ := Classical.not_imp.mp ht''
      obtain ⟨P, hP, hmass, second, Q, hQP, hQmass, x, hx, hxQ, hglobal⟩ :=
        hparents center frame (Ψ active i) hclock hflow hframe hdet (hgeometry active i hi) (henergy active i hi) t ht hbad
      by_cases hxactive : x ∈ active
      · exact (hnot ⟨P, hP, hmass, second, Q, hQP, hQmass, x, hx, hxQ, hglobal, hxactive⟩).elim
      · refine ⟨x, hhighAdmitted hx, hxactive,
          ⟨hglobal.2.1.1.le, hglobal.2.1.2.trans_le htime⟩, ?_⟩
        exact ⟨i, hi, t, ht, htime, hbad, P, hP, hmass, second, Q, hQP, hQmass, hx, hxQ, hglobal⟩
  exact split.exists_dynamic_signed_saturation_with_witnesses (ret := wide) chart A hA shells hshells cells hit H
    hrreg.1 hs hH hM hτ hfind good reason hresolve initial hinit

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
