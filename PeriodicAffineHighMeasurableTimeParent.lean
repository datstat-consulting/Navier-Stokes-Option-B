import PeriodicAffineHighSourceTimeMemLp
import PeriodicAffineHighTimeParent
import PeriodicAffineHighSourceTimeSupport

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A charged normalized-time source with high first input and a square
    budget creates a registered strict parent on its physical interval. -/
theorem SolvesOn.highFirst_measurable_physicalTime_source_has_active_parent
    {T ν reset rootScale origin t duration charge bound level current horizon C B : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ)) (ht : t ∈ Icc 0 duration)
    (hreset : 0 ≤ reset) (horigin : reset ≤ origin)
    (hinterval : origin < physicalTime scale origin t)
    (hcurrent : physicalTime scale origin t ≤ current) (hhorizon : physicalTime scale origin t ≤ horizon)
    (hfloor : 0 < RecurrentBlockBandExit.heatInputFloor rootScale)
    (hcharge : 0 < charge) (hbound : 0 < bound) (hC : 0 ≤ C)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hsource : HighFirstInputPhysicalL2SourceCoverage hu horizon charge bound J)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := rootScale)
      (d := (charge / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current)
    {Z : Type*} [NormedAddCommGroup Z] (z : ℝ → Z) (g : ℝ → PhysicalPeriodicSource)
    (hpoint : ∀ τ ∈ Icc 0 duration, (scale : ℝ) ^ 2 * ‖g τ‖ ^ 2 ≤ C * ‖z τ‖ ^ 2)
    (hzi : IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume 0 t)
    (hzbound : (∫ τ in Ioc 0 t, ‖z τ‖ ^ 2) ≤ B) (hbudget : C * B ≤ bound ^ 2)
    (hsupport : ∀ τ ∈ Icc 0 duration, ∀ m : PeriodicSourceIndex,
      frequencyMagnitude m.1.1 < 4 * RecurrentBlockBandExit.heatInputFloor rootScale →
        physicalPeriodicSourceBasis.repr (g τ) m = 0)
    (hmeas : AEStronglyMeasurable (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))
      (ownershipTimeMeasure origin (physicalTime scale origin t)))
    (hwork : charge ≤ |∫ q in Ioc origin (physicalTime scale origin t),
      (⟪(((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q),
        normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ).re|) :
    let d := charge / (4 * bound)
    let finish := physicalTime scale origin t
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.1) ∧
      d ^ 2 ≤ affineBundleChargeSq hu origin finish packets ∧
      ∃ second : Bool, ∃ P ⊆ packets,
        d ^ 2 / 4 ≤ affineBundleChargeSq hu origin finish P ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu reset finish level x := by
  have hg := memLp_physicalTime_source_of_square_budget scale ha ht hC z g hpoint hzi hmeas
  exact hu.highFirst_physicalTime_source_has_active_parent scale ha ht hreset horigin
    hinterval hcurrent hhorizon hfloor hcharge hbound hC J events active hsource hresolution
    z g hpoint hzi hzbound hbudget hsupport hg hwork

end NavierStokes
