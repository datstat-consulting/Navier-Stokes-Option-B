import PeriodicCoreBackwardRegistry
import PeriodicCoreFilterContinuity

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- One prefix registry extracts every charged backward window ending in
    that prefix under the core filter and adjoint derivative hypotheses. -/
theorem SolvesOn.exists_periodicCore_backwardRegular_packet_registry_on_prefix
    {T ν r horizon charge K S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hK : 0 < K) (hS : 0 < S) (O : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
    ∀ s ≤ horizon,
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
  obtain ⟨J, hJ⟩ := hu.exists_periodicCoreSource_parabolic_packet_registry hhorizon hcharge hK hS O
  refine ⟨J, ?_⟩
  intro s hs scale origin hscale q hq hlength p₀ p₂ p'₀ p'₂ Q C Q' C' z I start hp hQC hz hpoint hwork
  have hstart : 0 ≤ start := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le))
  have hstart_lt : start < s := by
    have hfactor : 0 < scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hscale)
    calc
      start < physicalTime scale origin (normalizedTime scale origin s) := by
        dsimp only [start, physicalTime]
        linarith [mul_lt_mul_of_pos_left hq.2 hfactor]
      _ = s := physicalTime_normalizedTime hscale.ne' origin s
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
  have hwindow : scale ^ 2 * (s - start) ≤ S := by
    calc
      _ = normalizedTime scale origin s - normalizedTime scale origin start := by
        dsimp only [normalizedTime]
        ring
      _ = normalizedTime scale origin s - q := by rw [hclock]
      _ ≤ S := hlength
  exact hJ hstart hstart_lt hs scale origin hscale hwindow p₀ p₂ Q C z hcont hpoint hwork

end NavierStokes
