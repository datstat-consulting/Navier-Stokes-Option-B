import PeriodicCoreSourceSaturation

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- Charged physical core tests ending before a receiver hit retain their
    packet bundle and an active, preassigned strict parent. -/
def CoreBackwardSourceCoverage {T ν reset scale ρ charge K S level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (O : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (events active : Finset FloorTaylorEvent) (q : ℝ) : Prop :=
  let d := charge / (2 * (K * Real.sqrt S))
  ∀ (origin finish : ℝ), finish ≤ q → (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) →
  ∀ w ∈ Ioo (normalizedTime scale origin reset) (normalizedTime scale origin finish),
    normalizedTime scale origin finish - w ≤ S →
  ∀ (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) (z : ℝ → PeriodicCoreEnergySpace O),
    let I := Icc (normalizedTime scale origin reset) (normalizedTime scale origin finish)
    let start := physicalTime scale origin w
    (∀ t ∈ I, ∀ k ∈ O, HasDerivWithinAt (fun v => p₀ v k) (p'₀ t k) I t ∧
      HasDerivWithinAt (fun v => p₂ v k) (p'₂ t k) I t) →
    (∀ t ∈ I, HasDerivWithinAt (fun v => (Q v).restrictScalars ℝ) (Q' t) I t ∧
      HasDerivWithinAt (fun v => (C v).restrictScalars ℝ) (C' t) I t) →
    (∀ t ∈ I, HasDerivWithinAt z ((periodicCoreEnergyViscosity O ν scale).adjoint (z t)) I t) →
    (∀ t ∈ Icc start finish, ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ scale * K) →
    charge ≤ |∫ t in Ioc start finish,
      (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
        (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
      d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
      ∃ second : Bool, ∃ P ⊆ packets,
        d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish P ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu reset finish level x

end NavierStokes
