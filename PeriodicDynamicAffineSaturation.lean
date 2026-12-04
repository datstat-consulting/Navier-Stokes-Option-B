import PeriodicDynamicAffineCoverage

open Filter MeasureTheory Set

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
variable {ret : RegeneratedRetest regs basePoint} {N : ℕ} {M radius τ : ℝ}

set_option maxHeartbeats 5000000 in
/-- Saturate signed chart work and affine tests that change with the
    active receiver, using one preassigned physical parent universe. -/
theorem FlexibleFloorWorkSplitRegistry.exists_dynamicAffine_signed_saturation
    {ι : Type*} {origin duration : ℝ}
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius)
    (A : ℝ) (hA : 0 ≤ A) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ)
    (hr : 0 ≤ r) (hs : s < T) (hH : 0 < H) (hM : 0 < M) (hτ : 0 < τ)
    (hfind : ∀ active ⊆ ret.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q)
    (hrorigin : r ≤ origin) (scaleUnit : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (labels : Finset ι) (Ψ : Register → ι → ℝ → Space → Space) (upper : ι → ℝ) (events : Register)
    (hclass : ∀ x ∈ events, x ∈ ret.events ∨
      ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale)
    (hparents : ∀ active ⊆ ret.events ∪ split.expandedEvents, ∀ i ∈ labels, ∀ t ∈ Icc 0 duration,
      upper i < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scaleUnit origin M u center frame (Ψ active i) z| →
      ∃ x ∈ events, AffineGlobalParent hu origin (physicalTime scaleUnit origin t) x)
    (initial : Register) (hinit : initial ⊆ ret.events ∪ split.expandedEvents) :
    ∃ final : Register, initial ⊆ final ∧ final ⊆ ret.events ∪ split.expandedEvents ∧
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
      (∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
        |queue.work chart (ret.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
          final part t| ≤ τ) ∧
      (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
      DynamicAffineParentCoverage hu (origin := origin) (M := M) (duration := duration)
        (floor := heatInputFloor scale) (q := q) scaleUnit center frame labels Ψ upper events final := by
  classical
  let all := ret.events ∪ split.expandedEvents
  let good (active : Register) (q : ℝ) := DynamicAffineParentCoverage hu
    (origin := origin) (M := M) (duration := duration) (floor := heatInputFloor scale) (q := q)
    scaleUnit center frame labels Ψ upper events active
  have hresolve (active : Register) (hactive : active ⊆ all) (q : ℝ) (_hq : q ∈ Ioo r s) :
      good active q ∨ ∃ x ∈ ret.events, x ∉ active ∧ x.2 ∈ Ico r q :=
    dynamicAffineParentCoverage_or_fresh (q := q) (floor := heatInputFloor scale) hu hrorigin scaleUnit center frame
      labels Ψ upper events ret.events active hclass (hparents active hactive)
  obtain ⟨history, _, hvalid, _, tail, hchain, htailvalid, hretained, i, hi, q, hq, hhit, hstable, hgood⟩ :=
    split.exists_dynamic_signed_saturation (ret := ret) chart A hA S hS cells hit H hr hs hH hM hτ hfind
      good hresolve initial hinit
  let before := (initial :: history).getLast (by simp)
  let final := (before :: tail).getLast (by simp)
  have hbefore : initial ⊆ before := (hvalid before (List.getLast_mem (by simp))).1
  have hbeforeFinal : before ⊆ final := hretained before (by simp [before])
  have hfinal : final ⊆ all := (htailvalid final (List.getLast_mem (by simp))).2
  exact ⟨final, hbefore.trans hbeforeFinal, hfinal, i, hi, q, hq, hhit, hstable.1, hstable.2, hgood⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
