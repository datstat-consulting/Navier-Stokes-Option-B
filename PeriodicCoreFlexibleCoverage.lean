import PeriodicUnifiedSourceCoverage
import PeriodicCoreSupportedContinuousCoverage

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- Supported source coverage with an independently specified parent
    charge. -/
def CoreSupportedSourceCoverageAt {T ν reset scale ρ charge K S d level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (O : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (events active : Finset FloorTaylorEvent) (q : ℝ) : Prop :=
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

/-- Continuous detector version of supported coverage with the same
    independent parent charge. -/
def CoreContinuousSourceCoverageAt {T ν reset scale ρ charge K S d level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (O : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (events active : Finset FloorTaylorEvent) (q : ℝ) : Prop :=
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
    ContinuousOn z I →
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

theorem CoreSupportedSourceCoverageAt.to_continuous
    {T ν reset scale ρ charge K S d level current : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    (hscale : 0 < scale) (O : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (events active : Finset FloorTaylorEvent)
    (hcoverage : CoreSupportedSourceCoverageAt (reset := reset) (scale := scale) (ρ := ρ)
      (charge := charge) (K := K) (S := S) (d := d) (level := level) hu O J events active current) :
    CoreContinuousSourceCoverageAt (reset := reset) (scale := scale) (ρ := ρ)
      (charge := charge) (K := K) (S := S) (d := d) (level := level) hu O J events active current := by
  intro origin finish hfinish hlo w hw hwidth p₀ p₂ p'₀ p'₂ Q C Q' C' z I start hp hQC hz hpoint hcharge
  have hclock : normalizedTime scale origin start = w := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hmaps : MapsTo (normalizedTime scale origin) (Icc start finish) I := by
    intro t ht
    exact ⟨hw.1.le.trans (hclock.symm.trans_le (normalizedTime_monotone scale origin ht.1)),
      normalizedTime_monotone scale origin ht.2⟩
  have hfilter := continuousOn_periodicCoreComplexFilter_of_derivatives O p₀ p₂ p'₀ p'₂ Q C Q' C' hp hQC
  have hcont := continuousOn_periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z hmaps hfilter hz
  exact hcoverage origin finish hfinish hlo w hw hwidth (periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z)
    hcont hpoint (fun t _ i hi => periodicCorePhysicalSourceTest_repr_eq_zero_of_notMem O scale origin p₀ p₂ Q C z t i hi)
    hcharge

set_option maxHeartbeats 6000000 in
/-- The unified L² registry and saturated high-window resolution imply
    supported-test coverage at their actual, smaller parent charge. -/
theorem SolvesOn.coreSupportedSourceCoverageAt_of_unified
    {T ν reset scale ρ charge K S bound level current horizon : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hreset : 0 ≤ reset) (hscale : 0 < scale) (hρ : 0 < ρ) (hcharge : 0 < charge)
    (hK : 0 ≤ K) (hS : 0 ≤ S) (hbound : 0 < bound) (hcurrent : current ≤ horizon)
    (hfloor : RecurrentBlockBandExit.heatInputFloor scale ≤ ρ * scale / 16)
    (hbudget : K * Real.sqrt S ≤ bound)
    (O : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hsource : SupportedPhysicalL2SourceCoverage hu horizon charge bound J)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := scale)
      (d := (charge / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current) :
    CoreSupportedSourceCoverageAt (reset := reset) (scale := scale) (ρ := ρ) (charge := charge)
      (K := K) (S := S) (d := (charge / (4 * bound)) / Real.sqrt 2)
      (level := level) hu O J events active current := by
  intro origin finish hfinish hlo w hw hwidth G start hcont hpoint hsupport hwork
  have hstartReset : reset ≤ start := (physicalTime_normalizedTime hscale.ne' origin reset).symm.trans_le
    (physicalTime_monotone scale origin hw.1.le)
  have hstart : 0 ≤ start := hreset.trans hstartReset
  have hinterval : start < finish := by
    have hfactor : 0 < scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hscale)
    calc
      start < physicalTime scale origin (normalizedTime scale origin finish) := by
        dsimp only [start, physicalTime]
        linarith [mul_lt_mul_of_pos_left hw.2 hfactor]
      _ = finish := physicalTime_normalizedTime hscale.ne' origin finish
  have hclock : normalizedTime scale origin start = w := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hwindow : scale ^ 2 * (finish - start) ≤ S := by
    calc
      _ = normalizedTime scale origin finish - normalizedTime scale origin start := by
        dsimp only [normalizedTime]
        ring
      _ = normalizedTime scale origin finish - w := by rw [hclock]
      _ ≤ S := hwidth
  have hroot : scale * Real.sqrt (finish - start) ≤ Real.sqrt S := by
    calc
      _ = Real.sqrt (scale ^ 2 * (finish - start)) := by
        rw [Real.sqrt_mul (sq_nonneg scale), Real.sqrt_sq hscale.le]
      _ ≤ _ := Real.sqrt_le_sqrt hwindow
  let μ := ownershipTimeMeasure start finish
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hpoint' : ∀ᵐ t ∂μ, ‖G t‖ ≤ scale * K := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with t ht
    exact hpoint t (Ioc_subset_Icc_self ht)
  have hG : MemLp G 2 μ := MemLp.of_bound
    ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) (scale * K) hpoint'
  have hnorm : ‖hG.toLp G‖ ≤ bound := by
    calc
      _ ≤ (scale * K) * Real.sqrt (finish - start) :=
        norm_toLp_annularSource_le hinterval (mul_nonneg hscale.le hK) hG hpoint'
      _ = K * (scale * Real.sqrt (finish - start)) := by ring
      _ ≤ K * Real.sqrt S := mul_le_mul_of_nonneg_left hroot hK
      _ ≤ bound := hbudget
  obtain ⟨packets, hlabels, hmass, second, P, hP, hPmass, x, hx, hxactive, hxP, hstrict⟩ :=
    hu.supportedPhysicalL2Source_has_active_parent hreset hscale hρ hcharge hbound hfloor J events active
      hsource hresolution hstartReset hinterval hfinish (hfinish.trans hcurrent) O hlo G hG hnorm hsupport hwork
  have hdsq : ((charge / (4 * bound)) / Real.sqrt 2) ^ 2 = (charge / (4 * bound)) ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨packets, hlabels, ?_, second, P, hP, ?_, x, hx, hxactive, hxP, hstrict⟩
  · rw [hdsq]
    have hdpos : 0 < charge / (4 * bound) := by positivity
    nlinarith [sq_nonneg (charge / (4 * bound))]
  · rw [hdsq]
    linarith only [hPmass]

end NavierStokes
