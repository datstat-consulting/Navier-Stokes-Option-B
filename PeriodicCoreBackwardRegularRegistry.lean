import PeriodicCoreBackwardRegistry
import PeriodicCoreFilterContinuity

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- A backward-window charge enters the fixed packet registry under the
    same filter and adjoint derivative hypotheses as the core crossing. -/
theorem SolvesOn.exists_periodicCore_backwardRegular_packet_registry
    {T ν r s charge K S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hs : s < T)
    (hcharge : 0 < charge) (hK : 0 < K) (hS : 0 < S) (O : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
    ∀ (scale origin : ℝ), 0 < scale →
    ∀ q ∈ Ioo (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedTime scale origin s - q ≤ S →
    ∀ (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
      (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
      (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) (z : ℝ → PeriodicCoreEnergySpace O),
      let I := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
      let start := physicalTime scale origin q
      (∀ t ∈ I, ∀ k ∈ O, HasDerivWithinAt (fun v => p₀ v k) (p'₀ t k) I t ∧
        HasDerivWithinAt (fun v => p₂ v k) (p'₂ t k) I t) →
      (∀ t ∈ I, HasDerivWithinAt (fun v => (Q v).restrictScalars ℝ) (Q' t) I t ∧
        HasDerivWithinAt (fun v => (C v).restrictScalars ℝ) (C' t) I t) →
      (∀ t ∈ I, HasDerivWithinAt z ((periodicCoreEnergyViscosity O ν scale).adjoint (z t)) I t) →
      (∀ t ∈ Icc start s, ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ scale * K) →
      charge ≤ |∫ t in Ioc start s,
        (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ P, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
          (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
        (charge / (2 * (K * Real.sqrt S))) ^ 2 ≤
          ∑ j ∈ P, ‖∫ t in Ioc start s,
            ⟪ownershipInteractionPacketAtom (r := start) (s := s) j t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨J, hJ⟩ := hu.exists_periodicCore_backwardWindow_packet_registry hr hs hcharge hK hS O
  refine ⟨J, ?_⟩
  intro scale origin hscale q hq hlength p₀ p₂ p'₀ p'₂ Q C Q' C' z I start hp hQC hz hpoint hwork
  have hclock : normalizedTime scale origin start = q := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hmaps : MapsTo (normalizedTime scale origin) (Icc start s) I := by
    intro t ht
    exact ⟨hq.1.le.trans (hclock.symm.trans_le (normalizedTime_monotone scale origin ht.1)),
      normalizedTime_monotone scale origin ht.2⟩
  have hfilter := continuousOn_periodicCoreComplexFilter_of_derivatives O p₀ p₂ p'₀ p'₂ Q C Q' C' hp hQC
  have hzc : ContinuousOn z I := fun t ht => (hz t ht).continuousWithinAt
  have hcont := continuousOn_periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z hmaps hfilter hzc
  exact hJ scale origin hscale q hq hlength p₀ p₂ Q C z hcont hpoint hwork

end NavierStokes
