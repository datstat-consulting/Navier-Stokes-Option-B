import PeriodicCoreNormalizedResidualSource
import PeriodicCoreMixedSourceWindow

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The three in-band complement residuals in their equation order. -/
def periodicCoreMixedResidualIndex (j : Fin 3) : Fin 8 := ![3, 4, 5] j

/-- Factors needed when the complement is normalized to a contraction. -/
def periodicCoreMixedResidualFactor (j : Fin 3) : ℝ := ![2, 2, 4] j

noncomputable def periodicCoreMixedResidualFilters (O : Finset WaveVector)
    (A : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (j : Fin 3) :
    (PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) ×
      (PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) :=
  let H := periodicCoreHalfComplement O A
  ![(H, A), (A, H), (H, H)] j

set_option maxHeartbeats 4000000 in
/-- Each in-band residual has exactly the indicated multiple of a physical
    source pairing on the same selected time interval. -/
theorem SolvesOn.integral_periodicCoreInBandResidual_eq_normalized_source
    {T ν scale origin start finish : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale)
    (hstart : 0 ≤ start) (hinterval : start ≤ finish) (hfinish : finish < T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (p₀ p₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (j : Fin 3) :
    let P (τ : ℝ) := periodicCoreModeFilter O
      (periodicCoreSignalFilter O (p₀ τ) (p₂ τ) ((Q τ).restrictScalars ℝ) ((C τ).restrictScalars ℝ))
    let A (τ : ℝ) := periodicCoreComplexFilter O (p₀ τ) (p₂ τ) (Q τ) (C τ)
    let F (τ : ℝ) := (periodicCoreMixedResidualFilters O (A τ) j).1
    let G (τ : ℝ) := (periodicCoreMixedResidualFilters O (A τ) j).2
    let zd (τ : ℝ) := (periodicCoreEnergyMap O (P τ)).adjoint (z τ)
    let c (τ : ℝ) := velocityFourierCoeff (fun y => u (y, physicalTime scale origin τ))
    (∫ τ in Ioc (normalizedTime scale origin start) (normalizedTime scale origin finish),
      ⟪periodicCoreEnergyTransport O scale
        (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) (periodicCoreMixedResidualIndex j)), z τ⟫_ℝ) =
      periodicCoreMixedResidualFactor j *
        ∫ t in Ioc start finish, (⟪periodicCorePhysicalMixedSourceTest O scale origin F G zd t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re := by
  intro P A F G zd c
  rw [hu.integral_periodicCorePhysicalMixedSource_eq_mixedModes hscale hstart hinterval hfinish O hO F G zd,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet
    (Ioc (normalizedTime scale origin start) (normalizedTime scale origin finish)) from measurableSet_Ioc)] with τ hτ
  have htime := physicalTime_mem_Ico hscale.ne' hstart hfinish (Ioc_subset_Icc_self hτ)
  have hw := hu.smoothPeriodicSolenoidal_slice htime
  have hres := real_inner_periodicCoreInBandResiduals_eq_normalized_source hw.1 hw.2.1 ν scale hscale O hO
    (p₀ τ) (p₂ τ) (Q τ) (C τ) (P' τ) (z τ)
  have hpair := real_inner_periodicCoreMixedModes_eq_source hw.1 hw.2.1 hscale O hO (F τ) (G τ) (zd τ)
  rw [hpair]
  fin_cases j
  · simpa [periodicCoreMixedResidualIndex, periodicCoreMixedResidualFactor, periodicCoreMixedResidualFilters,
      F, G, zd, A, P, c] using hres.1
  · simpa [periodicCoreMixedResidualIndex, periodicCoreMixedResidualFactor, periodicCoreMixedResidualFilters,
      F, G, zd, A, P, c] using hres.2.1
  · simpa [periodicCoreMixedResidualIndex, periodicCoreMixedResidualFactor, periodicCoreMixedResidualFilters,
      F, G, zd, A, P, c] using hres.2.2

end NavierStokes
