import PeriodicCoreFloorThreshold
import PeriodicCoreBackwardRegularRegistry

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 9000000 in
/-- The source and strict-parent registries are fixed before choosing the
    backward detector and crossing window. A charged core window then
    identifies a first-hit parent at one fixed activity level. -/
theorem SolvesOn.exists_uniform_strict_core_source_registries
    {T ν reset charge K S ρ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hreset : reset ∈ Ico 0 T)
    (hcharge : 0 < charge) (hK : 0 < K) (hS : 0 < S) (hρ : 0 < ρ) :
    let d := charge / (2 * (K * Real.sqrt S))
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ horizon < T,
    ∀ O : Finset WaveVector,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude n) ∧
      ∀ origin : ℝ, (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) →
      ∀ q ∈ Ioo (normalizedTime scale origin reset) (normalizedTime scale origin horizon),
      normalizedTime scale origin horizon - q ≤ S →
      ∀ (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
        (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
        (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) (z : ℝ → PeriodicCoreEnergySpace O),
        let I := Icc (normalizedTime scale origin reset) (normalizedTime scale origin horizon)
        let start := physicalTime scale origin q
        (∀ t ∈ I, ∀ k ∈ O, HasDerivWithinAt (fun v => p₀ v k) (p'₀ t k) I t ∧
          HasDerivWithinAt (fun v => p₂ v k) (p'₂ t k) I t) →
        (∀ t ∈ I, HasDerivWithinAt (fun v => (Q v).restrictScalars ℝ) (Q' t) I t ∧
          HasDerivWithinAt (fun v => (C v).restrictScalars ℝ) (C' t) I t) →
        (∀ t ∈ I, HasDerivWithinAt z ((periodicCoreEnergyViscosity O ν scale).adjoint (z t)) I t) →
        (∀ t ∈ Icc start horizon, ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ scale * K) →
        charge ≤ |∫ t in Ioc start horizon,
          (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
        ∃ packets : Finset OwnershipInteractionPacketIndex,
          (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
            (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
          d ^ 2 ≤ affineBundleChargeSq hu start horizon packets ∧
          ∃ second : Bool, ∃ P ⊆ packets,
            d ^ 2 / 2 ≤ affineBundleChargeSq hu start horizon P ∧
            ∃ x ∈ events, x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
              AffineStrictParentAtLevel hu reset horizon level x := by
  intro d
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨level, hlevel, Λ₁, hΛ₁, hparents⟩ := hu.exists_uniform_strict_core_packet_parents hν hreset hd
  obtain ⟨Λ₂, hΛ₂, hfloor⟩ := exists_core_above_heatInputFloor hρ
  let Λ := max Λ₁ Λ₂
  have hΛ : 1 ≤ Λ := hΛ₁.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale horizon hh O
  have hscale₁ : Λ₁ ≤ scale := (le_max_left _ _).trans hscale
  have hscale₂ : Λ₂ ≤ scale := (le_max_right _ _).trans hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans hscale)
  obtain ⟨J, hsource⟩ := hu.exists_periodicCore_backwardRegular_packet_registry hreset.1 hh hcharge hK hS O
  obtain ⟨events, hevents, hparent⟩ := hparents scale hscale₁ horizon hh J
  refine ⟨J, events, hevents, ?_⟩
  intro origin hlo q hq hwindow p₀ p₂ p'₀ p'₂ Q C Q' C' z I start hp hQC hz hpoint hwork
  obtain ⟨packets, hlabels, hmass⟩ := hsource scale origin hscale₀ q hq hwindow
    p₀ p₂ p'₀ p'₂ Q C Q' C' z hp hQC hz hpoint hwork
  obtain ⟨second, P, hsub, _, hmass', x, hx, hxP, hstrict⟩ :=
    hparent scale origin ρ hscale₀ hρ (hfloor scale hscale₂) O hlo horizon le_rfl q hq packets hlabels hmass
  exact ⟨packets, hlabels, hmass, second, P, hsub, hmass', x, hx, hxP, hstrict⟩

end NavierStokes
