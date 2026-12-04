import PeriodicCoreMixedResidual
import PeriodicCoreMixedPairing

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 4000000 in
/-- The three in-band complement residuals transpose to physical source
    tests with their respective ordered input filters. -/
theorem real_inner_periodicCoreInBandResiduals_eq_source {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u)
    (ν scale : ℝ) (hscale : 0 < scale) (O : Finset WaveVector) (hO : 0 ∉ O)
    (p₀ p₂ : WaveVector → ℝ) (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (P' : ModeState O →L[ℝ] ModeState O) (z : PeriodicCoreEnergySpace O) :
    let P := periodicCoreModeFilter O
      (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
    let A := periodicCoreComplexFilter O p₀ p₂ Q C
    let D := ContinuousLinearMap.id ℂ (PeriodicCoreEnergySpace O) - A
    let c := velocityFourierCoeff u
    let z' := (periodicCoreEnergyMap O P).adjoint z
    let H (F G : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) :=
      (⟪periodicCoreMixedSourceTest 1 O F G (periodicCoreSourceProfile O scale z'),
        normalizedFourierSource hu hper zero_lt_one⟫_ℂ).re
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 3), z⟫_ℝ = H D A ∧
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 4), z⟫_ℝ = H A D ∧
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 5), z⟫_ℝ = H D D := by
  intro P A D c z' H
  let x := periodicCoreEnergyEquiv O (fun k => c k)
  let w := modeValue O (fun k => c k)
  let v := modeValue O (P (fun k => c k))
  have hAx : (periodicCoreEnergyEquiv O).symm (A x) = P (fun k => c k) := by
    simp only [A, periodicCoreComplexFilter_apply, x, ContinuousLinearEquiv.symm_apply_apply, P]
  have hDx : (periodicCoreEnergyEquiv O).symm (D x) =
      (fun k : {k // k ∈ O} => c k) - P (fun k => c k) := by
    change (periodicCoreEnergyEquiv O).symm (x - A x) = _
    rw [map_sub, hAx]
    simp only [x, ContinuousLinearEquiv.symm_apply_apply]
  have hv : modeValue O ((periodicCoreEnergyEquiv O).symm (A x)) = v := by rw [hAx]
  have hd : modeValue O ((periodicCoreEnergyEquiv O).symm (D x)) = w - v := by
    rw [hDx]
    funext k
    by_cases hk : k ∈ O <;> simp [modeValue, hk, w, v]
  have hthree := real_inner_periodicCoreMixedModes_eq_source hu hper hscale O hO D A z'
  have hfour := real_inner_periodicCoreMixedModes_eq_source hu hper hscale O hO A D z'
  have hfive := real_inner_periodicCoreMixedModes_eq_source hu hper hscale O hO D D z'
  change ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O
    (modeValue O ((periodicCoreEnergyEquiv O).symm (D x)))
    (modeValue O ((periodicCoreEnergyEquiv O).symm (A x))))), z'⟫_ℝ = H D A at hthree
  change ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O
    (modeValue O ((periodicCoreEnergyEquiv O).symm (A x)))
    (modeValue O ((periodicCoreEnergyEquiv O).symm (D x))))), z'⟫_ℝ = H A D at hfour
  change ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O
    (modeValue O ((periodicCoreEnergyEquiv O).symm (D x)))
    (modeValue O ((periodicCoreEnergyEquiv O).symm (D x))))), z'⟫_ℝ = H D D at hfive
  rw [hd, hv] at hthree
  rw [hv, hd] at hfour
  rw [hd] at hfive
  change ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 3), z⟫_ℝ = H D A ∧
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 4), z⟫_ℝ = H A D ∧
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 5), z⟫_ℝ = H D D
  constructor
  · rw [real_inner_periodicCoreResidual_three_eq_mixed]
    simpa only [w, v, z'] using hthree
  constructor
  · rw [real_inner_periodicCoreResidual_four_eq_mixed]
    simpa only [w, v, z'] using hfour
  · rw [real_inner_periodicCoreResidual_five_eq_mixed]
    simpa only [w, v, z'] using hfive

end NavierStokes
