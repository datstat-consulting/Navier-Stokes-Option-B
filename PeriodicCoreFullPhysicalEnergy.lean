import PeriodicCoreFullPhysicalSource
import AnnularForcedAdjointUniform

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The physical full-source test is square-integrably controlled by the
    forcing of the backward adjoint on the same parabolic window. -/
theorem periodicCoreFullPhysicalSourceTest_energy_le
    {scale origin r s κ R : ℝ} (hscale : 0 < scale) (hrs : r ≤ s) (hκ : 0 < κ) (hR : 0 ≤ R)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (A : ℝ → PeriodicCoreEnergySpace O →L[ℝ] PeriodicCoreEnergySpace O)
    (g z : ℝ → PeriodicCoreEnergySpace O) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    ContinuousOn A I → ContinuousOn g I →
    (∀ t ∈ I, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ) →
    (∀ t ∈ I, HasDerivWithinAt z ((A t).adjoint (z t) - g t) I t) → z b = 0 →
    (∫ t in Ioc r s, ‖periodicCoreFullPhysicalSourceTest O hO scale origin z t‖ ^ 2) ≤
      (360 * R) * κ⁻¹ ^ 2 * ∫ t in a..b, ‖g t‖ ^ 2 := by
  intro a b I hA hg hcoercive hz hterminal
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hzc : ContinuousOn z I := fun t ht => (hz t ht).continuousWithinAt
  have hclock : MapsTo (normalizedTime scale origin) (Icc r s) I := by
    intro t ht
    exact ⟨normalizedTime_monotone scale origin ht.1, normalizedTime_monotone scale origin ht.2⟩
  have hclockc : ContinuousOn (normalizedTime scale origin) (Icc r s) := by
    unfold normalizedTime
    fun_prop
  have hG := continuousOn_periodicCoreFullPhysicalSourceTest O hO scale origin z hclock hzc
  have hW : ContinuousOn (fun t => scale ^ 2 * (360 * R) * ‖z (normalizedTime scale origin t)‖ ^ 2)
      (Icc r s) := (((hzc.comp hclockc hclock).norm.pow 2).const_mul (scale ^ 2 * (360 * R)))
  have htest : (∫ t in Ioc r s, ‖periodicCoreFullPhysicalSourceTest O hO scale origin z t‖ ^ 2) ≤
      ∫ t in Ioc r s, scale ^ 2 * (360 * R) * ‖z (normalizedTime scale origin t)‖ ^ 2 := by
    rw [← intervalIntegral.integral_of_le hrs, ← intervalIntegral.integral_of_le hrs]
    apply intervalIntegral.integral_mono_on hrs ((hG.norm.pow 2).intervalIntegrable_of_Icc hrs)
      (hW.intervalIntegrable_of_Icc hrs)
    intro t ht
    have h := norm_periodicCoreFullPhysicalSourceTest_le (origin := origin) hscale hR O hO hhi z t
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsquare
    exact hsquare.trans_eq (by ring)
  have hpull : (∫ t in Ioc r s, scale ^ 2 * (360 * R) * ‖z (normalizedTime scale origin t)‖ ^ 2) =
      (360 * R) * ∫ t in a..b, ‖z t‖ ^ 2 := by
    have h := integral_normalizedTime_pullback_real (origin := origin) hscale hrs (fun t => (360 * R) * ‖z t‖ ^ 2)
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul] at h
    simpa only [mul_assoc] using h
  have henergy := (annular_forced_adjoint_uniform_energy hab hκ A g z hA hg hcoercive hz hterminal).2
  have hinv : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ.ne'
  have hzbound : (∫ t in a..b, ‖z t‖ ^ 2) ≤ κ⁻¹ ^ 2 * ∫ t in a..b, ‖g t‖ ^ 2 := by
    calc
      _ = κ⁻¹ * (κ * ∫ t in a..b, ‖z t‖ ^ 2) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ κ⁻¹ * (κ⁻¹ * ∫ t in a..b, ‖g t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr hκ.le)
      _ = _ := by ring
  exact (htest.trans_eq hpull).trans ((mul_le_mul_of_nonneg_left hzbound (by positivity)).trans_eq (by ring))

end NavierStokes
