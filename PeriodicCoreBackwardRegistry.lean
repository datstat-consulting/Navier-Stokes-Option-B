import PeriodicCoreSourceRegistryWindow
import PeriodicCoreBackwardPhysicalCharge

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The interval and physical test produced by a backward core crossing
    feed a registry fixed on the regular prefix before the crossing is
    chosen. The charge remains attached to that same physical interval. -/
theorem SolvesOn.exists_periodicCore_backwardWindow_packet_registry
    {T ν r s charge K S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hs : s < T)
    (hcharge : 0 < charge) (hK : 0 < K) (hS : 0 < S) (O : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
    ∀ (scale origin : ℝ), 0 < scale →
    ∀ q ∈ Ioo (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedTime scale origin s - q ≤ S →
    ∀ (p₀ p₂ : ℝ → WaveVector → ℝ)
      (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (z : ℝ → PeriodicCoreEnergySpace O),
      let start := physicalTime scale origin q
      ContinuousOn (periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z) (Icc start s) →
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
  obtain ⟨J, hJ⟩ := hu.exists_periodicCoreSource_parabolic_packet_registry hs hcharge hK hS O
  refine ⟨J, ?_⟩
  intro scale origin hscale q hq hlength p₀ p₂ Q C z start hcont hpoint hwork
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
  have hwindow : scale ^ 2 * (s - start) ≤ S := by
    calc
      _ = normalizedTime scale origin s - normalizedTime scale origin start := by
        dsimp only [normalizedTime]
        ring
      _ = normalizedTime scale origin s - q := by rw [hclock]
      _ ≤ S := hlength
  exact hJ hstart hstart_lt le_rfl scale origin hscale hwindow p₀ p₂ Q C z hcont hpoint hwork

end NavierStokes
