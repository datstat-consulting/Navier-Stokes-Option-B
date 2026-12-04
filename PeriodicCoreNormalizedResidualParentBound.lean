import PeriodicCoreNormalizedResidualWindow
import PeriodicCoreMixedSourceParentBound
import PeriodicCoreFilterContinuity

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 6000000 in
/-- A charged in-band complement residual selects an active strict source
    parent on the same backward window. -/
theorem SolvesOn.periodicCoreInBandResidual_has_active_parent_of_bound
    {T ν scale origin r s ρ R δ S L level current : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (hδ : 0 < δ)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (hL : Real.sqrt ((R / ρ) ^ 4 * (360 * R)) ≤ L)
    (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent) (j : Fin 3) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let P (τ : ℝ) := periodicCoreModeFilter O
      (periodicCoreSignalFilter O (p₀ τ) (p₂ τ) ((Q τ).restrictScalars ℝ) ((C τ).restrictScalars ℝ))
    let A (τ : ℝ) := periodicCoreComplexFilter O (p₀ τ) (p₂ τ) (Q τ) (C τ)
    let F (τ : ℝ) := (periodicCoreMixedResidualFilters O (A τ) j).1
    let G (τ : ℝ) := (periodicCoreMixedResidualFilters O (A τ) j).2
    let zd (τ : ℝ) := (periodicCoreEnergyMap O (P τ)).adjoint (z τ)
    let c (τ : ℝ) := velocityFourierCoeff (fun y => u (y, physicalTime scale origin τ))
    let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
    let d := (δ / 4) / (2 * (L * Real.sqrt S))
    CoreSupportedSourceCoverage (reset := r) (scale := scale) (ρ := ρ) (charge := δ / 4)
      (K := L) (S := S) (level := level) hu O J events active current → s ≤ current →
    ∀ w ∈ Ioo a b, b - w ≤ S →
    (∀ t ∈ I, ∀ k ∈ O, HasDerivWithinAt (fun v => p₀ v k) (p'₀ t k) I t ∧
      HasDerivWithinAt (fun v => p₂ v k) (p'₂ t k) I t) →
    (∀ t ∈ I, HasDerivWithinAt (fun v => (Q v).restrictScalars ℝ) (Q' t) I t ∧
      HasDerivWithinAt (fun v => (C v).restrictScalars ℝ) (C' t) I t) →
    ContinuousOn z I → (∀ t ∈ I, ‖A t‖ ≤ 1 ∧ ‖z t‖ ≤ 1) →
    δ ≤ |∫ t in w..b, ⟪periodicCoreEnergyTransport O scale
      (periodicCoreResidualModes ν scale (P t) (P' t) (c t) (periodicCoreMixedResidualIndex j)), z t⟫_ℝ| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ l ∈ packets, l.2 ∈ J ∧ (ownershipInputPacketModes l.2.1 ∩ O).Nonempty ∧
        (ownershipInputPacketModes l.2.2 ∩ O).Nonempty) ∧
      d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) s packets ∧
      ∃ second : Bool, ∃ V ⊆ packets,
        d ^ 2 / 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) s V ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = V.image (fun l => if second then l.2.2 else l.2.1) ∧
          AffineStrictParentAtLevel hu r s level x := by
  intro a b I P A F G zd c K d hcoverage hcurrent w hw hwidth hp hQC hz hbound hcharge
  let start := physicalTime scale origin w
  have hstart : 0 ≤ start := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hw.1.le))
  have hstarts : start ≤ s := (physicalTime_monotone scale origin hw.2.le).trans_eq
    (physicalTime_normalizedTime hscale.ne' origin s)
  have hclock : normalizedTime scale origin start = w := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hA : ContinuousOn A I :=
    continuousOn_periodicCoreComplexFilter_of_derivatives O p₀ p₂ p'₀ p'₂ Q C Q' C' hp hQC
  have hP : ContinuousOn P I := by
    intro t ht
    exact (hasDerivWithinAt_periodicCoreModeFilter O (hasDerivWithinAt_periodicCoreSignalFilter O
      (fun k hk => (hp t ht k hk).1) (fun k hk => (hp t ht k hk).2)
      (hQC t ht).1 (hQC t ht).2)).continuousWithinAt
  have hH : ContinuousOn (fun t => periodicCoreHalfComplement O (A t)) I :=
    continuousOn_periodicCoreHalfComplement O hA
  have hF : ContinuousOn F I := by
    fin_cases j
    · simpa [F, periodicCoreMixedResidualFilters] using hH
    · simpa [F, periodicCoreMixedResidualFilters] using hA
    · simpa [F, periodicCoreMixedResidualFilters] using hH
  have hG : ContinuousOn G I := by
    fin_cases j
    · simpa [G, periodicCoreMixedResidualFilters] using hA
    · simpa [G, periodicCoreMixedResidualFilters] using hH
    · simpa [G, periodicCoreMixedResidualFilters] using hH
  have hzd : ContinuousOn zd I := continuousOn_periodicCoreAdjointDetector O hP hz
  have hunit (t : ℝ) (ht : t ∈ I) : ‖F t‖ ≤ 1 ∧ ‖G t‖ ≤ 1 ∧ ‖zd t‖ ≤ 1 := by
    have hAt := (hbound t ht).1
    have hHt := norm_periodicCoreHalfComplement_le O (A t) hAt
    have hmap : ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      have hh := (A t).le_opNorm x
      rw [show A t = periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t) from rfl,
        periodicCoreComplexFilter_apply] at hh
      change ‖periodicCoreEnergyMap O (P t) x‖ ≤ _ at hh
      exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hAt)
    have hzdt : ‖zd t‖ ≤ 1 := (norm_periodicCoreAdjointDetector_le O (P t) (z t) hmap).trans (hbound t ht).2
    fin_cases j
    · exact ⟨hHt, hAt, hzdt⟩
    · exact ⟨hAt, hHt, hzdt⟩
    · exact ⟨hHt, hHt, hzdt⟩
  have hphysical : δ / 4 ≤ |∫ t in Ioc start s,
      (⟪periodicCorePhysicalMixedSourceTest O scale origin F G zd t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| := by
    have heq := hu.integral_periodicCoreInBandResidual_eq_normalized_source (origin := origin) hscale hstart hstarts hs
      O hO p₀ p₂ Q C P' z j
    rw [hclock] at heq
    change (∫ t in Ioc w b, ⟪periodicCoreEnergyTransport O scale
      (periodicCoreResidualModes ν scale (P t) (P' t) (c t) (periodicCoreMixedResidualIndex j)), z t⟫_ℝ) =
      periodicCoreMixedResidualFactor j * ∫ t in Ioc start s,
        (⟪periodicCorePhysicalMixedSourceTest O scale origin F G zd t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re at heq
    rw [← intervalIntegral.integral_of_le hw.2.le] at heq
    rw [heq, abs_mul] at hcharge
    have hnonneg := abs_nonneg (∫ t in Ioc start s,
      (⟪periodicCorePhysicalMixedSourceTest O scale origin F G zd t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re)
    have hfactor : |periodicCoreMixedResidualFactor j| ≤ (4 : ℝ) := by
      fin_cases j <;> norm_num [periodicCoreMixedResidualFactor]
    have hupper := mul_le_mul_of_nonneg_right hfactor hnonneg
    linarith
  exact hu.periodicCoreMixedSource_has_active_parent_of_bound (origin := origin) hscale hρ hR O hO hlo hhi hL F G zd J events active
    hcoverage hcurrent w hw hwidth hF hG hzd hunit hphysical

end NavierStokes
