import PeriodicHighFirstInputSourceRegistry
import PeriodicRegisteredWindowResolution

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxHeartbeats 12000000 in
/-- Dynamic saturation covers charged tests with a high first input and
    records a strict parent on the detected window. -/
theorem exists_recurrent_highFirst_source_stage_history
    {charge bound : ℝ} (hν : 0 < ν) (hrreg : r ∈ Ico 0 T)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    let d := charge / (4 * bound)
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ s < T,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Register,
      UnrestrictedPhysicalL2SourceCoverage hu s charge bound J ∧
      SupportedPhysicalL2SourceCoverage hu s charge bound J ∧
      HighFirstInputPhysicalL2SourceCoverage hu s charge bound J ∧
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ (B floor exitCharge detector testConstant aboveTestConstant b payment : ℝ)
      (seeds : Finset WaveVector)
      (exit : RecurrentBlockBandExit hu r s scale B floor exitCharge detector testConstant aboveTestConstant seeds)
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
            (d := d / Real.sqrt 2) (level := level) hu J events q x) initial final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        RegisteredHighWindowResolution (reset := r) (scale := scale) (d := d / Real.sqrt 2)
          (level := level) hu J events final q ∧
        ∀ start finish : ℝ, r ≤ start → start < finish → finish ≤ q →
        ∀ (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure start finish)),
          ‖hG.toLp G‖ ≤ bound →
          (∀ t ∈ Ioc start finish, ∀ i : PeriodicSourceIndex,
            frequencyMagnitude i.1.1 < 4 * heatInputFloor scale →
              physicalPeriodicSourceBasis.repr (G t) i = 0) →
          charge ≤ |∫ t in Ioc start finish, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
          ∃ packets : Finset OwnershipInteractionPacketIndex,
            (∀ j ∈ packets, j.2 ∈ J ∧ ownershipInputPacketAboveFloor (heatInputFloor scale) j.2.1) ∧
            d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
            ∃ second : Bool, ∃ P ⊆ packets,
              d ^ 2 / 4 ≤ affineBundleChargeSq hu start finish P ∧
              ∃ x ∈ events, x ∈ final ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
                AffineStrictParentAtLevel hu r finish level x := by
  intro d
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdsmall : 0 < d / Real.sqrt 2 := by positivity
  obtain ⟨level, hlevel, Λ, hΛ, hstage⟩ :=
    exists_recurrent_registered_chargedWindow_stage_history (hu := hu) hν hrreg hdsmall
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale s hs
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans hscale)
  obtain ⟨J, hsource, hcore, hfirst⟩ := hu.exists_highFirstInputPhysicalSourceCoverage hs hcharge hbound
  obtain ⟨events, hevents, hsaturation⟩ := hstage scale hscale s hs J
  refine ⟨J, events, hsource, hcore, hfirst, hevents, ?_⟩
  intro B floor exitCharge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
    ret N M radius τ hM wide queue split chart A hA shells hshells cells hit H hH hτ hfind initial hinit
  obtain ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, _hgood, hparents⟩ :=
    hsaturation B floor exitCharge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
      ret N M radius τ hM queue split chart A hA shells hshells cells hit H hH hτ hfind initial hinit
  have hresolution : RegisteredHighWindowResolution (reset := r) (scale := scale) (d := d / Real.sqrt 2)
      (level := level) hu J events final q := hparents
  refine ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hresolution, ?_⟩
  intro start finish hstart hinterval hfinish G hG hnorm hsupport hcharge'
  have hfinishS : finish ≤ s := hfinish.trans hq.2.le
  have hfloor : 0 < heatInputFloor scale := by
    unfold heatInputFloor
    positivity
  exact hu.highFirstInputPhysicalL2Source_has_active_parent hrreg.1 hfloor le_rfl hcharge hbound
    J events final hfirst hresolution hstart hinterval hfinish hfinishS G hG hnorm hsupport hcharge'

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
