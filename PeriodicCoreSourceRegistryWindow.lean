import PeriodicCoreSourceRegistry

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- A parabolic window turns the physical pointwise source bound into a
    scale-independent packet-registry bound. -/
theorem SolvesOn.exists_periodicCoreSource_parabolic_packet_registry
    {T ν horizon charge K S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hK : 0 < K) (hS : 0 < S) (O : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ horizon →
    ∀ (scale origin : ℝ), 0 < scale → scale ^ 2 * (b - a) ≤ S →
    ∀ (p₀ p₂ : ℝ → WaveVector → ℝ)
      (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (z : ℝ → PeriodicCoreEnergySpace O),
      ContinuousOn (periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z) (Icc a b) →
      (∀ t ∈ Icc a b, ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ scale * K) →
      charge ≤ |∫ t in Ioc a b,
        (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ P, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
          (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
        (charge / (2 * (K * Real.sqrt S))) ^ 2 ≤
          ∑ j ∈ P, ‖∫ t in Ioc a b,
            ⟪ownershipInteractionPacketAtom (r := a) (s := b) j t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨J, hJ⟩ := hu.exists_periodicCoreSource_packet_registry hhorizon hcharge
    (mul_pos hK (Real.sqrt_pos.mpr hS)) O
  refine ⟨J, ?_⟩
  intro a b ha hab hb scale origin hscale hwindow p₀ p₂ Q C z hcont hpoint hwork
  have hroot : scale * Real.sqrt (b - a) ≤ Real.sqrt S := by
    calc
      _ = Real.sqrt (scale ^ 2 * (b - a)) := by
        rw [Real.sqrt_mul (sq_nonneg scale), Real.sqrt_sq hscale.le]
      _ ≤ _ := Real.sqrt_le_sqrt hwindow
  have hnorm : (scale * K) * Real.sqrt (b - a) ≤ K * Real.sqrt S := by
    calc
      _ = K * (scale * Real.sqrt (b - a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot hK.le
  exact hJ ha hab hb scale origin p₀ p₂ Q C z (scale * K)
    (mul_nonneg hscale.le hK.le) hcont hpoint hnorm hwork

end NavierStokes
