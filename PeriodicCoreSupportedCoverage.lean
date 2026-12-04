import PeriodicCoreSupportedSaturation

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Every charged, supported physical test before the receiver hit retains
    a packet bundle and an active preassigned strict parent. -/
def CoreSupportedSourceCoverage {T ν reset scale ρ charge K S level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (O : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (events active : Finset FloorTaylorEvent) (q : ℝ) : Prop :=
  let d := charge / (2 * (K * Real.sqrt S))
  ∀ (origin finish : ℝ), finish ≤ q → (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) →
  ∀ w ∈ Ioo (normalizedTime scale origin reset) (normalizedTime scale origin finish),
    normalizedTime scale origin finish - w ≤ S →
  ∀ G : ℝ → PhysicalPeriodicSource,
    let start := physicalTime scale origin w
    ContinuousOn G (Icc start finish) → (∀ t ∈ Icc start finish, ‖G t‖ ≤ scale * K) →
    (∀ t ∈ Ioc start finish, ∀ i ∉ periodicCoreSourcePairs O,
      physicalPeriodicSourceBasis.repr (G t) i = 0) →
    charge ≤ |∫ t in Ioc start finish,
      (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
        (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
      d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
      ∃ second : Bool, ∃ P ⊆ packets,
        d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish P ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu reset finish level x

end NavierStokes
