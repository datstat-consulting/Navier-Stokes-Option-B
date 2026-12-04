import PeriodicDynamicAffineHighLowCoverage
import PeriodicReceiverSourceExpansion
import PeriodicDynamicAffineHighLowHorizon
import PeriodicDynamicAffineHighLowEnergy

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxHeartbeats 8000000 in
/-- Saturate the receiver using high parents and a source bound fixed by
    the common integrated test-energy budget. -/
theorem exists_recurrent_dynamicAffine_highLow_stage_energy
    {duration θ R E L d budget : ℝ}
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hrreg : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 < d) (hbudget : 0 ≤ budget) :
    ∃ Λ ≥ (1 : ℝ), ∀ s < T, ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧
      ∀ (scaleUnit : ℝˣ), Λ ≤ (scaleUnit : ℝ) →
      let a : ℝ := scaleUnit
      let M := a ^ θ
      let bound := 1 + Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d ∧
      ∀ (B floor charge detector testConstant aboveTestConstant b payment : ℝ)
        (seeds : Finset WaveVector)
        (exit : RecurrentBlockBandExit hu r s a B floor charge detector testConstant aboveTestConstant seeds)
        (regs : exit.RegeneratedInputRegistries b payment) (basePoint : Space),
      ∀ origin : ℝ, r ≤ origin →
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events highEvents : Register,
      (∀ x ∈ highEvents, ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor a ≤ frequencyMagnitude n) ∧
      ∀ (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scaleUnit origin) (Icc 0 duration) (Icc 0 s) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scaleUnit origin t))) (a⁻¹ ^ 2) center frame (Icc 0 duration) →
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
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        DynamicAffineHighLowCoverage (origin := origin) (M := M) (duration := duration)
          (floor := heatInputFloor a) (q := q) (d := d) (bound := bound)
          hu scaleUnit center frame modes J labels Ψ events highEvents final := by
  classical
  obtain ⟨Λ, hΛ, hprefix⟩ := hu.exists_recurrent_dynamicAffine_highLow_energy hν hmean
    hrreg hduration hθ₁ hθ₂ hE hR hL hd hbudget
  refine ⟨Λ, hΛ, ?_⟩
  intro s hs
  obtain ⟨modes, hmodes, hstage⟩ := hprefix s hs
  refine ⟨modes, hmodes, ?_⟩
  intro scaleUnit hscale a M bound
  obtain ⟨hreset, hstage'⟩ := hstage scaleUnit hscale
  refine ⟨hreset, ?_⟩
  intro B floor charge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
  intro origin hrorigin
  obtain ⟨J, events, highEvents, hhighEvents, hparents⟩ :=
    hstage' origin (hrreg.1.trans hrorigin) (heatInputFloor a)
  refine ⟨J, events, highEvents, hhighEvents, ?_⟩
  intro center frame hclock hflow hframe hdet ι labels Ψ hgeometry henergy ret N radius τ wide queue split chart
    A hA shells hshells cells hit H hH hτ hfind initial hinit
  let all := wide.events ∪ split.expandedEvents
  let good (active : Register) (q : ℝ) := DynamicAffineHighLowCoverage
    (origin := origin) (M := M) (duration := duration) (floor := heatInputFloor a)
    (q := q) (d := d) (bound := bound) hu scaleUnit center frame modes J labels Ψ events highEvents active
  have hM : 0 < M := Real.rpow_pos_of_pos (zero_lt_one.trans_le (hΛ.trans hscale)) _
  have hhighAdmitted : highEvents ⊆ wide.events := by
    intro x hx
    rcases ret.addSourceEvents_admitted_or_below highEvents hx with hadmitted | ⟨n, hn, hbelow⟩
    · exact Finset.mem_union_right _ hadmitted
    · exact (hbelow.not_ge (hhighEvents x hx n hn)).elim
  have hresolve (active : Register) (_hactive : active ⊆ all) (q : ℝ) (_hq : q ∈ Ioo r s) :
      good active q ∨ ∃ x ∈ wide.events, x ∉ active ∧ x.2 ∈ Ico r q := by
    by_cases hdone : good active q
    · exact Or.inl hdone
    · right
      change ¬ DynamicAffineHighLowCoverage (origin := origin) (M := M) (duration := duration)
        (floor := heatInputFloor a) (q := q) (d := d) (bound := bound)
        hu scaleUnit center frame modes J labels Ψ events highEvents active at hdone
      unfold DynamicAffineHighLowCoverage at hdone
      obtain ⟨i, hi⟩ := not_forall.mp hdone
      obtain ⟨hi, hi'⟩ := Classical.not_imp.mp hi
      obtain ⟨t, ht⟩ := not_forall.mp hi'
      obtain ⟨ht, ht'⟩ := Classical.not_imp.mp ht
      obtain ⟨htime, ht''⟩ := Classical.not_imp.mp ht'
      obtain ⟨hbad, hnot⟩ := Classical.not_imp.mp ht''
      obtain ⟨P, hPne, hP, hmass, hexact, hsplit⟩ :=
        hparents center frame hclock hflow hframe hdet ι labels Ψ hgeometry henergy active i hi t ht hbad
      rcases hsplit with ⟨second, Q, hQP, hQmass, x, hx, hxQ, hglobal⟩ | hlow
      · by_cases hxactive : x ∈ active
        · exact (hnot ⟨P, hPne, hP, hmass, hexact,
            Or.inl ⟨second, Q, hQP, hQmass, x, hx, hxQ, hglobal, hxactive⟩⟩).elim
        · exact ⟨x, hhighAdmitted hx, hxactive,
            ⟨hrorigin.trans hglobal.2.1.1, hglobal.2.1.2.trans_le htime⟩⟩
      · exact (hnot ⟨P, hPne, hP, hmass, hexact, Or.inr hlow⟩).elim
  obtain ⟨history, _, hvalid, _, tail, hchain, htailvalid, hretained, i, hi, q, hq, hhit, hstable, hgood⟩ :=
    split.exists_dynamic_signed_saturation (ret := wide) chart A hA shells hshells cells hit H
      hrreg.1 hs hH hM hτ hfind good hresolve initial hinit
  let before := (initial :: history).getLast (by simp)
  let final := (before :: tail).getLast (by simp)
  have hbefore : initial ⊆ before := (hvalid before (List.getLast_mem (by simp))).1
  have hbeforeFinal : before ⊆ final := hretained before (by simp [before])
  have hfinal : final ⊆ all := (htailvalid final (List.getLast_mem (by simp))).2
  exact ⟨final, hbefore.trans hbeforeFinal, hfinal, i, hi, q, hq, hhit, hstable.1, hstable.2, hgood⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
