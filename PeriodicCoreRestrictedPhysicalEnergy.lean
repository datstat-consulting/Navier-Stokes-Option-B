import PeriodicCoreRestrictedPhysicalSource

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- Physical source energy is controlled by the normalized detector energy,
    uniformly over the choice of ordered input restriction. -/
theorem periodicCoreRestrictedPhysicalSourceTest_energy_le
    {scale origin r s R : ℝ} (hscale : 0 < scale) (hrs : r ≤ s) (hR : 0 ≤ R)
    (O : Finset WaveVector) (hO : 0 ∉ O) (S : Set PeriodicSourceIndex)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) (z : ℝ → PeriodicCoreEnergySpace O) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    ContinuousOn z (Icc a b) →
    (∫ t in Ioc r s, ‖periodicCoreRestrictedPhysicalSourceTest O hO S scale origin z t‖ ^ 2) ≤
      (360 * R) * ∫ t in a..b, ‖z t‖ ^ 2 := by
  intro a b hzc
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hclock : MapsTo (normalizedTime scale origin) (Icc r s) (Icc a b) := by
    intro t ht
    exact ⟨normalizedTime_monotone scale origin ht.1, normalizedTime_monotone scale origin ht.2⟩
  have hclockc : ContinuousOn (normalizedTime scale origin) (Icc r s) := by
    unfold normalizedTime
    fun_prop
  have hG := continuousOn_periodicCoreRestrictedPhysicalSourceTest O hO S scale origin z hclock hzc
  have hW : ContinuousOn (fun t => scale ^ 2 * (360 * R) * ‖z (normalizedTime scale origin t)‖ ^ 2)
      (Icc r s) := (((hzc.comp hclockc hclock).norm.pow 2).const_mul (scale ^ 2 * (360 * R)))
  have htest : (∫ t in Ioc r s, ‖periodicCoreRestrictedPhysicalSourceTest O hO S scale origin z t‖ ^ 2) ≤
      ∫ t in Ioc r s, scale ^ 2 * (360 * R) * ‖z (normalizedTime scale origin t)‖ ^ 2 := by
    rw [← intervalIntegral.integral_of_le hrs, ← intervalIntegral.integral_of_le hrs]
    apply intervalIntegral.integral_mono_on hrs ((hG.norm.pow 2).intervalIntegrable_of_Icc hrs)
      (hW.intervalIntegrable_of_Icc hrs)
    intro t ht
    have h := norm_periodicCoreRestrictedPhysicalSourceTest_le (origin := origin) hscale hR O hO S hhi z t
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsquare
    exact hsquare.trans_eq (by ring)
  have hpull : (∫ t in Ioc r s, scale ^ 2 * (360 * R) * ‖z (normalizedTime scale origin t)‖ ^ 2) =
      (360 * R) * ∫ t in a..b, ‖z t‖ ^ 2 := by
    have h := integral_normalizedTime_pullback_real (origin := origin) hscale hrs (fun t => (360 * R) * ‖z t‖ ^ 2)
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul] at h
    simpa only [mul_assoc] using h
  exact htest.trans_eq hpull

end NavierStokes
