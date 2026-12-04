import PeriodicCoreFullSourceEnergy
import PeriodicCoreFullPhysicalEnergy
import PeriodicCoreLinearResidualContinuity

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 4000000 in
/-- Both normalized and physical full-source tests of a linear-residual
    adjoint have a mode-count-independent energy bound in terms of the
    original residual detector. -/
theorem periodicCoreLinearAdjoint_source_energy_le
    {ν scale origin r s ρ R M : ℝ}
    (hν : 0 < ν) (hscale : 0 < scale) (hrs : r ≤ s)
    (hρ : 0 < ρ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (φ z : ℝ → PeriodicCoreEnergySpace O) (j : Fin 2) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let A := periodicCoreEnergyViscosity O ν scale
    let B (t : ℝ) := periodicCoreLinearResidualOperator O ν scale (P t) (P' t) j
    let g (t : ℝ) := (B t).adjoint (φ t)
    let κ := ν * ρ ^ 2
    let C := M + 2 * (ν * R ^ 2)
    ContinuousOn P I → ContinuousOn P' I → ContinuousOn φ I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∀ t ∈ I, HasDerivWithinAt z (A.adjoint (z t) - g t) I t) → z b = 0 →
    (∫ t in a..b, ‖periodicFullConvectionSourceTest hscale O hO
      (periodicCoreSourceProfile O scale (z t))‖ ^ 2) ≤
      (360 * R) * κ⁻¹ ^ 2 * C ^ 2 * ∫ t in a..b, ‖φ t‖ ^ 2 ∧
    (∫ t in Ioc r s, ‖periodicCoreFullPhysicalSourceTest O hO scale origin z t‖ ^ 2) ≤
      (360 * R) * κ⁻¹ ^ 2 * C ^ 2 * ∫ t in a..b, ‖φ t‖ ^ 2 := by
  intro a b I A B g κ C hP hP' hφ hbound hz hterminal
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hB : ContinuousOn B I := continuousOn_periodicCoreLinearResidualOperator O ν scale hP hP' j
  have hg : ContinuousOn g I := (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hB).clm_apply hφ
  have hcoercive (t : ℝ) (_ht : t ∈ I) (x : PeriodicCoreEnergySpace O) :
      κ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ := periodicCoreEnergyViscosity_coercive hν.le hscale hρ.le O hlo x
  have hgBound (t : ℝ) (ht : t ∈ I) : ‖g t‖ ≤ C * ‖φ t‖ := by
    calc
      _ ≤ ‖(B t).adjoint‖ * ‖φ t‖ := ((B t).adjoint).le_opNorm (φ t)
      _ = ‖B t‖ * ‖φ t‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (norm_periodicCoreLinearResidualOperator_le hν.le hscale hM O hhi (P t) (P' t)
          (hbound t ht).1 (hbound t ht).2 j) (norm_nonneg _)
  have hgIntegral : (∫ t in a..b, ‖g t‖ ^ 2) ≤ C ^ 2 * ∫ t in a..b, ‖φ t‖ ^ 2 := by
    calc
      _ ≤ ∫ t in a..b, C ^ 2 * ‖φ t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on hab ((hg.norm.pow 2).intervalIntegrable_of_Icc hab)
          (((hφ.norm.pow 2).const_mul (C ^ 2)).intervalIntegrable_of_Icc hab)
        intro t ht
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hgBound t ht) 2
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hnormalized := periodicCoreFullSourceTest_energy_le hab hκ hscale hR O hO hhi
    (fun _ => A) g z continuousOn_const hg hcoercive hz hterminal
  have hphysical := periodicCoreFullPhysicalSourceTest_energy_le (origin := origin) hscale hrs hκ hR O hO hhi
    (fun _ => A) g z continuousOn_const hg hcoercive hz hterminal
  have hcoeff : 0 ≤ (360 * R) * κ⁻¹ ^ 2 := by positivity
  constructor
  · exact hnormalized.trans ((mul_le_mul_of_nonneg_left hgIntegral hcoeff).trans_eq (by ring))
  · exact hphysical.trans ((mul_le_mul_of_nonneg_left hgIntegral hcoeff).trans_eq (by ring))

end NavierStokes
