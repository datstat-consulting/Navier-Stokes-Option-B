import PeriodicDynamicAffineAutomaticSourceStage
import PeriodicReceiverSourceExpansion

open Filter MeasureTheory Set

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {exit : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : exit.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxHeartbeats 6000000 in
/-- Insert the preassigned affine records into the receiver before building
    its work queue. Every record is then admitted or has a below-floor input. -/
theorem exists_recurrent_dynamicAffine_expanded_stage
    {duration θ R E L d : ℝ}
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hs : s < T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧
      ∀ (scaleUnit : ℝˣ), Λ ≤ (scaleUnit : ℝ) →
      let a : ℝ := scaleUnit
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d ∧
      ∀ origin : ℝ, r ≤ origin →
      ∃ events : Register, events.card ≤ 1 ∧
      ∀ (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scaleUnit origin) (Icc 0 duration) (Icc 0 s) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scaleUnit origin t))) (a⁻¹ ^ 2) center frame (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(frame t).toContinuousLinearMap‖ ≤ E ∧ ‖(frame t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Register → ι → ℝ → Space → Space),
        (∀ active i, i ∈ labels → MovingAffineTestGeometry duration R L frame (Ψ active i)) →
      ∀ (ret : RegeneratedRetest regs basePoint) (N : ℕ) (radius τ : ℝ),
      let wide := ret.addSourceEvents events
      ∀ (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
        (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius),
      ∀ (A : ℝ) (hA : 0 ≤ A) (shells : Register → Finset ℕ) (hshells : ∀ active, shells active ⊆ Finset.range N),
      ∀ (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ),
        0 < H → 0 < τ →
        (∀ active ⊆ wide.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q) →
      ∀ initial ⊆ wide.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        DynamicAffineParentCoverage hu (origin := origin) (M := M) (duration := duration)
          (floor := heatInputFloor scale) (q := q) scaleUnit center frame labels Ψ (fun _ => 2 * d) events final := by
  classical
  obtain ⟨Λ, hΛ, modes, hmodes, hstage⟩ := exists_recurrent_dynamicAffine_automaticBound_stage
    (exit := exit) (regs := regs) (basePoint := basePoint) hν hmean hr hs hduration hθ₁ hθ₂ hE hR hL hd
  refine ⟨Λ, hΛ, modes, hmodes, ?_⟩
  intro scaleUnit hscale a M
  obtain ⟨hreset, hstage'⟩ := hstage scaleUnit hscale
  refine ⟨hreset, ?_⟩
  intro origin hrorigin
  obtain ⟨events, hcard, hparents⟩ := hstage' origin hrorigin
  refine ⟨events, hcard, ?_⟩
  intro center frame hclock hflow hframe ι labels Ψ hgeometry ret N radius τ wide queue split chart
    A hA shells hshells cells hit H hH hτ hfind initial hinit
  have hclass : ∀ x ∈ events, x ∈ wide.events ∨
      ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale := by
    intro x hx
    rcases ret.addSourceEvents_admitted_or_below events hx with hadmitted | hbelow
    · exact Or.inl (Finset.mem_union_right _ hadmitted)
    · exact Or.inr hbelow
  exact hparents center frame hclock hflow hframe ι labels Ψ hgeometry wide N radius τ queue split chart
    A hA shells hshells cells hit H hH hτ hfind hclass initial hinit

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
