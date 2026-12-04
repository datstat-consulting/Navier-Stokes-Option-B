import PeriodicCoreMixedSourceContinuity
import PeriodicCoreSupportedCoverage

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- A charged supported mixed source test selects an active strict parent. -/
theorem SolvesOn.periodicCoreMixedSource_has_active_parent_of_bound
    {T ν scale origin r s ρ R δ S L level current : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 < R)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (hL : Real.sqrt ((R / ρ) ^ 4 * (360 * R)) ≤ L)
    (P Q : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (z : ℝ → PeriodicCoreEnergySpace O) (J : Finset OwnershipSpatialSourceIndex)
    (events active : Finset FloorTaylorEvent) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
    let d := δ / (2 * (L * Real.sqrt S))
    CoreSupportedSourceCoverage (reset := r) (scale := scale) (ρ := ρ) (charge := δ)
      (K := L) (S := S) (level := level) hu O J events active current → s ≤ current →
    ∀ w ∈ Ioo a b, b - w ≤ S →
    ContinuousOn P I → ContinuousOn Q I → ContinuousOn z I →
    (∀ t ∈ I, ‖P t‖ ≤ 1 ∧ ‖Q t‖ ≤ 1 ∧ ‖z t‖ ≤ 1) →
    δ ≤ |∫ t in Ioc (physicalTime scale origin w) s,
      (⟪periodicCorePhysicalMixedSourceTest O scale origin P Q z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
        (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
      d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) s packets ∧
      ∃ second : Bool, ∃ V ⊆ packets,
        d ^ 2 / 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) s V ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = V.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu r s level x := by
  intro a b I K d hcoverage hcurrent w hw hwidth hP hQ hz hbound hcharge
  let start := physicalTime scale origin w
  have hclock : normalizedTime scale origin start = w := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hmaps : MapsTo (normalizedTime scale origin) (Icc start s) I := by
    intro t ht
    exact ⟨hw.1.le.trans (hclock.symm.trans_le (normalizedTime_monotone scale origin ht.1)),
      normalizedTime_monotone scale origin ht.2⟩
  have hcont := continuousOn_periodicCorePhysicalMixedSourceTest O scale origin P Q z hmaps hP hQ hz
  have hpoint : ∀ t ∈ Icc start s, ‖periodicCorePhysicalMixedSourceTest O scale origin P Q z t‖ ≤ scale * L := by
    intro t ht
    have ht' := hmaps ht
    have hb := norm_periodicCorePhysicalMixedSourceTest_le hscale hρ hR O hO hlo hhi P Q z t
      (hbound _ ht').1 (hbound _ ht').2.1
    calc
      _ ≤ scale * K * ‖z (normalizedTime scale origin t)‖ := hb
      _ ≤ scale * K := mul_le_of_le_one_right (by positivity) (hbound _ ht').2.2
      _ ≤ scale * L := mul_le_mul_of_nonneg_left hL hscale.le
  exact hcoverage origin s hcurrent hlo w hw hwidth (periodicCorePhysicalMixedSourceTest O scale origin P Q z)
    hcont hpoint (fun t _ i hi => periodicCorePhysicalMixedSourceTest_repr_eq_zero_of_notMem O scale origin P Q z t i hi)
    hcharge

end NavierStokes
