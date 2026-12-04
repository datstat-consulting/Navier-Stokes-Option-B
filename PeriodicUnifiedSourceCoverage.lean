import PeriodicUnifiedSourceRegistry
import PeriodicRegisteredWindowResolution
import PeriodicCoreStrictRegistry

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Core-supported L² tests retain packets meeting the core in both input
    slots of the same preassigned source registry. -/
def SupportedPhysicalL2SourceCoverage {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (horizon charge bound : ℝ) (J : Finset OwnershipSpatialSourceIndex) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ horizon →
  ∀ (O : Finset WaveVector) (G : ℝ → PhysicalPeriodicSource)
    (hG : MemLp G 2 (ownershipTimeMeasure a b)), ‖hG.toLp G‖ ≤ bound →
    (∀ t ∈ Ioc a b, ∀ i ∉ periodicCoreSourcePairs O, physicalPeriodicSourceBasis.repr (G t) i = 0) →
    charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ P, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
        (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
      (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu a b P

theorem SolvesOn.exists_unifiedPhysicalSourceCoverage
    {T ν horizon charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
      UnrestrictedPhysicalL2SourceCoverage hu horizon charge bound J ∧
      SupportedPhysicalL2SourceCoverage hu horizon charge bound J :=
  hu.exists_unifiedPhysicalSourceRegistry hhorizon hcharge hbound

/-- A charged core-supported source test has an active strict parent on
    any window before the receiver hit when the heat floor lies below its
    core band. -/
theorem SolvesOn.supportedPhysicalL2Source_has_active_parent
    {T ν reset scale ρ charge bound level current horizon start finish : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hreset : 0 ≤ reset) (hscale : 0 < scale) (hρ : 0 < ρ) (hcharge : 0 < charge) (hbound : 0 < bound)
    (hfloor : RecurrentBlockBandExit.heatInputFloor scale ≤ ρ * scale / 16)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hsource : SupportedPhysicalL2SourceCoverage hu horizon charge bound J)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := scale)
      (d := (charge / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current)
    (hstart : reset ≤ start) (hinterval : start < finish) (hcurrent : finish ≤ current) (hhorizon : finish ≤ horizon)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure start finish))
    (hnorm : ‖hG.toLp G‖ ≤ bound)
    (hsupport : ∀ t ∈ Ioc start finish, ∀ i ∉ periodicCoreSourcePairs O, physicalPeriodicSourceBasis.repr (G t) i = 0)
    (hwork : charge ≤ |∫ t in Ioc start finish, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re|) :
    let d := charge / (4 * bound)
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
        (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧ d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
      ∃ second : Bool, ∃ P ⊆ packets,
        d ^ 2 / 4 ≤ affineBundleChargeSq hu start finish P ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu reset finish level x := by
  intro d
  obtain ⟨packets, hlabels, hmass⟩ := hsource (hreset.trans hstart) hinterval hhorizon O G hG hnorm hsupport hwork
  have hhigh (j : OwnershipInteractionPacketIndex) (hj : j ∈ packets) :
      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.1 ∨
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.2 := by
    left
    have hcore := ownershipInputPacketAboveFloor_of_core_contact (mul_pos hρ hscale) O hlo j.2.1 (hlabels j hj).2.1
    exact fun n hn => hfloor.trans (hcore n hn)
  have hdsq : (d / Real.sqrt 2) ^ 2 = d ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hmass' : (d / Real.sqrt 2) ^ 2 ≤ affineBundleChargeSq hu start finish packets := by
    rw [hdsq]
    have hdpos : 0 < d := by dsimp only [d]; positivity
    nlinarith [sq_nonneg d]
  obtain ⟨second, P, hP, hPmass, x, hx, hxactive, hxP, hstrict⟩ :=
    hresolution start finish hstart hinterval hcurrent packets (fun j hj => (hlabels j hj).1) hhigh hmass'
  refine ⟨packets, hlabels, hmass, second, P, hP, ?_, x, hx, hxactive, hxP, hstrict⟩
  rw [hdsq] at hPmass
  linarith only [hPmass]

end NavierStokes
