import PeriodicCoreMixedResidualSource
import PeriodicCoreMixedContractions

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 4000000 in
/-- Normalize the in-band complement before transposing the three mixed
    residuals. One or two complement inputs contribute factors two or four. -/
theorem real_inner_periodicCoreInBandResiduals_eq_normalized_source {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u)
    (ν scale : ℝ) (hscale : 0 < scale) (O : Finset WaveVector) (hO : 0 ∉ O)
    (p₀ p₂ : WaveVector → ℝ) (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (P' : ModeState O →L[ℝ] ModeState O) (z : PeriodicCoreEnergySpace O) :
    let P := periodicCoreModeFilter O
      (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
    let A := periodicCoreComplexFilter O p₀ p₂ Q C
    let H := periodicCoreHalfComplement O A
    let c := velocityFourierCoeff u
    let z' := (periodicCoreEnergyMap O P).adjoint z
    let pair (F G : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) :=
      (⟪periodicCoreMixedSourceTest 1 O F G (periodicCoreSourceProfile O scale z'),
        normalizedFourierSource hu hper zero_lt_one⟫_ℂ).re
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 3), z⟫_ℝ = 2 * pair H A ∧
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 4), z⟫_ℝ = 2 * pair A H ∧
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 5), z⟫_ℝ = 4 * pair H H := by
  intro P A H c z' pair
  let D := ContinuousLinearMap.id ℂ (PeriodicCoreEnergySpace O) - A
  have hD : D = (2 : ℂ) • H := by
    dsimp only [D, H, periodicCoreHalfComplement]
    rw [smul_smul]
    norm_num
  have hv : ∀ k ∈ O, waveDot k (periodicCoreSourceProfile O scale z' k) = 0 :=
    fun k _ => waveDot_periodicCoreSourceProfile O scale z' k
  have hleft (F G : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) :
      pair ((2 : ℂ) • F) G = 2 * pair F G := by
    dsimp only [pair]
    rw [inner_periodicCoreMixedSourceTest_smul_left hu hper zero_lt_one O hO (2 : ℂ) F G _ hv]
    simp
  have hright (F G : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) :
      pair F ((2 : ℂ) • G) = 2 * pair F G := by
    dsimp only [pair]
    rw [inner_periodicCoreMixedSourceTest_smul_right hu hper zero_lt_one O hO (2 : ℂ) F G _ hv]
    simp
  have h := real_inner_periodicCoreInBandResiduals_eq_source hu hper ν scale hscale O hO p₀ p₂ Q C P' z
  change ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 3), z⟫_ℝ = pair D A ∧
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 4), z⟫_ℝ = pair A D ∧
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 5), z⟫_ℝ = pair D D at h
  rcases h with ⟨h3, h4, h5⟩
  simp only [hD, hleft, hright] at h3 h4 h5
  exact ⟨h3, h4, by linarith⟩

end NavierStokes
