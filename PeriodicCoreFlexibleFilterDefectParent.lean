import PeriodicCoreFilterDefectWindow
import PeriodicCoreFlexibleCoverage
import PeriodicCoreContinuousSourceCoverage

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- A charged quadratic filter-defect residual selects an active strict
    source parent through the continuous-detector registry. -/
theorem SolvesOn.periodicCoreFilterDefect_has_active_parent_at
    {T ν scale origin r s ρ R δ S d level current : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (hδ : 0 < δ) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let P (τ : ℝ) := periodicCoreModeFilter O
      (periodicCoreSignalFilter O (p₀ τ) (p₂ τ) ((Q τ).restrictScalars ℝ) ((C τ).restrictScalars ℝ))
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
    CoreContinuousSourceCoverageAt (reset := r) (scale := scale) (ρ := ρ) (charge := δ)
      (K := 2 * K) (S := S) (d := d) (level := level) hu O J events active current → s ≤ current →
    ∀ w ∈ Ioo a b, b - w ≤ S →
    (∀ t ∈ I, ∀ k ∈ O, HasDerivWithinAt (fun v => p₀ v k) (p'₀ t k) I t ∧
      HasDerivWithinAt (fun v => p₂ v k) (p'₂ t k) I t) →
    (∀ t ∈ I, HasDerivWithinAt (fun v => (Q v).restrictScalars ℝ) (Q' t) I t ∧
      HasDerivWithinAt (fun v => (C v).restrictScalars ℝ) (C' t) I t) →
    ContinuousOn z I → (∀ t ∈ I, ‖z t‖ ≤ Real.exp (-(ν * ρ ^ 2) * (b - t))) →
    (∀ t ∈ I, ‖periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)‖ ≤ 1) →
    δ ≤ |∫ t in w..b,
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P t) (P' t) (c t) 2), z t⟫_ℝ| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
        (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
      d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) s packets ∧
      ∃ second : Bool, ∃ V ⊆ packets,
        d ^ 2 / 2 ≤ affineBundleChargeSq hu (physicalTime scale origin w) s V ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = V.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu r s level x := by
  intro a b I P c K hcoverage hcurrent w hw hwidth hp hQC hz hdec hfilter hcharge
  let start := physicalTime scale origin w
  let zd := periodicCoreFilterDefectDetector O P z
  have hstart : 0 ≤ start := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hw.1.le))
  have hstarts : start ≤ s := (physicalTime_monotone scale origin hw.2.le).trans_eq
    (physicalTime_normalizedTime hscale.ne' origin s)
  have hclock : normalizedTime scale origin start = w := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hP : ContinuousOn P I := by
    intro t ht
    exact (hasDerivWithinAt_periodicCoreModeFilter O (hasDerivWithinAt_periodicCoreSignalFilter O
      (fun k hk => (hp t ht k hk).1) (fun k hk => (hp t ht k hk).2)
      (hQC t ht).1 (hQC t ht).2)).continuousWithinAt
  have hzd : ContinuousOn zd I := continuousOn_periodicCoreFilterDefectDetector O hP hz
  have hphysical : δ ≤ |∫ t in Ioc start s,
      (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C zd t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| := by
    have heq := hu.integral_periodicCoreFilterDefect_eq_physicalSource (origin := origin) hscale hstart hstarts hs
      O hO p₀ p₂ Q C P' z
    rw [hclock] at heq
    rw [heq, abs_neg, ← intervalIntegral.integral_of_le hw.2.le]
    exact hcharge
  have hpoint : ∀ t ∈ Icc start s,
      ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C zd t‖ ≤ scale * (2 * K) := by
    intro t ht
    have hτ : normalizedTime scale origin t ∈ I := by
      refine ⟨hw.1.le.trans ?_, normalizedTime_monotone scale origin ht.2⟩
      exact hclock.symm.trans_le (normalizedTime_monotone scale origin ht.1)
    have hunit : ‖z (normalizedTime scale origin t)‖ ≤ 1 :=
      (hdec _ hτ).trans (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ ν * ρ ^ 2))
          (sub_nonneg.mpr hτ.2)))
    have hb := norm_periodicCoreFilterDefectPhysicalSourceTest_le hscale hρ hR O hO hlo hhi
      p₀ p₂ Q C z t (hfilter _ hτ)
    exact hb.trans (mul_le_of_le_one_right (by positivity) hunit)
  exact hcoverage origin s hcurrent hlo w hw hwidth p₀ p₂ p'₀ p'₂ Q C Q' C' zd hp hQC hzd hpoint hphysical

end NavierStokes
