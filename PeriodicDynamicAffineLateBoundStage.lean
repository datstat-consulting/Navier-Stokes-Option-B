import PeriodicDynamicAffineLateBoundParents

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
/-- Choose the source bound after the cutoff and scale, then fix the parent
    universe and saturate tests that change with the active receiver. -/
theorem exists_recurrent_dynamicAffine_lateBound_stage
    {duration θ R E L d : ℝ}
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hs : s < T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧
      ∀ (scaleUnit : ℝˣ), Λ ≤ (scaleUnit : ℝ) →
      let a : ℝ := scaleUnit
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d ∧
      ∀ origin : ℝ, r ≤ origin → ∀ Btest : ℝ, 0 < Btest →
      ∃ events : Register, events.card ≤ 1 ∧
      ∀ (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scaleUnit origin) (Icc 0 duration) (Icc 0 s) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scaleUnit origin t))) (a⁻¹ ^ 2) center frame (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(frame t).toContinuousLinearMap‖ ≤ E ∧ ‖(frame t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Register → ι → ℝ → Space → Space),
        (∀ active i, i ∈ labels → MovingAffineTestAdmissible scaleUnit origin M duration R L Btest modes center frame (Ψ active i)) →
      ∀ (ret : RegeneratedRetest regs basePoint) (N : ℕ) (radius τ : ℝ),
      ∀ (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
        (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius),
      ∀ (A : ℝ) (hA : 0 ≤ A) (shells : Register → Finset ℕ) (hshells : ∀ active, shells active ⊆ Finset.range N),
      ∀ (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ),
        0 < H → 0 < τ →
        (∀ active ⊆ ret.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q) →
        (∀ x ∈ events, x ∈ ret.events ∨
          ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) →
      ∀ initial ⊆ ret.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ ret.events ∪ split.expandedEvents ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (ret.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        DynamicAffineParentCoverage hu (origin := origin) (M := M) (duration := duration)
          (floor := heatInputFloor scale) (q := q) scaleUnit center frame labels Ψ (fun _ => 2 * d) events final := by
  classical
  have hrs : r < s := exit.time_mem.1.trans exit.time_mem.2
  obtain ⟨Λ, hΛ, modes, hmodes, hstage⟩ := hu.exists_recurrent_dynamicAffine_lateBound_parents hν hmean
    ⟨hr, hrs.trans hs⟩ hs hduration hθ₁ hθ₂ hE hL hd
  refine ⟨Λ, hΛ, modes, hmodes, ?_⟩
  intro scaleUnit hscale a M
  obtain ⟨hreset, hstage'⟩ := hstage scaleUnit hscale
  refine ⟨hreset, ?_⟩
  intro origin hrorigin Btest hBtest
  obtain ⟨events, hcard, hparents⟩ := hstage' origin (hr.trans hrorigin) Btest hBtest
  refine ⟨events, hcard, ?_⟩
  intro center frame hclock hflow hframe ι labels Ψ hadmissible ret N radius τ queue split chart A hA shells hshells
    cells hit H hH hτ hfind hclass initial hinit
  have hM : 0 < M := Real.rpow_pos_of_pos (zero_lt_one.trans_le (hΛ.trans hscale)) _
  have hparents' : ∀ active ⊆ ret.events ∪ split.expandedEvents, ∀ i ∈ labels, ∀ t ∈ Icc 0 duration,
      (fun _ : ι => 2 * d) i < |∫ z in (0 : ℝ)..t,
        parabolicAffineMovingLowSourceTrace scaleUnit origin M u center frame (Ψ active i) z| →
      ∃ x ∈ events, AffineGlobalParent hu origin (physicalTime scaleUnit origin t) x := by
    intro active _ i hi t ht hbad
    exact hparents center frame hclock hflow hframe ι labels Ψ hadmissible active i hi t ht hbad
  exact split.exists_dynamicAffine_signed_saturation (ret := ret) chart A hA shells hshells cells hit H
    hr hs hH hM hτ hfind hrorigin scaleUnit center frame labels Ψ (fun _ => 2 * d) events hclass hparents' initial hinit

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
