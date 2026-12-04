import PeriodicCoreRestrictedBandBound
import PeriodicCoreRestrictedContinuity
import PeriodicCoreFullPhysicalSource

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- An ordered input restriction of the full physical-clock source test. -/
noncomputable def periodicCoreRestrictedPhysicalSourceTest
    (O : Finset WaveVector) (hO : 0 ∉ O) (S : Set PeriodicSourceIndex) (scale origin : ℝ)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) : PhysicalPeriodicSource :=
  let τ := normalizedTime scale origin t
  ((scale : ℂ) ^ 2) • periodicRestrictedConvectionSourceTest zero_lt_one O hO
    (periodicCoreSourceProfile O scale (z τ)) S

theorem continuousOn_periodicCoreRestrictedPhysicalSourceTest
    {I J : Set ℝ} (O : Finset WaveVector) (hO : 0 ∉ O) (S : Set PeriodicSourceIndex)
    (scale origin : ℝ) (z : ℝ → PeriodicCoreEnergySpace O)
    (hclock : MapsTo (normalizedTime scale origin) J I) (hz : ContinuousOn z I) :
    ContinuousOn (periodicCoreRestrictedPhysicalSourceTest O hO S scale origin z) J := by
  have htest : ContinuousOn (fun t => periodicRestrictedConvectionSourceTest zero_lt_one O hO
      (periodicCoreSourceProfile O scale (z t)) S) I :=
    continuousOn_periodicRestrictedConvectionSourceTest O hO S
      (fun k _ => continuousOn_periodicCoreSourceProfile O scale hz k)
  have hclockc : ContinuousOn (normalizedTime scale origin) J := by
    unfold normalizedTime
    fun_prop
  exact (htest.comp hclockc hclock).const_smul _

/-- The physical-clock test has the same scale-uniform detector bound as
    the unrestricted full-source test. -/
theorem norm_periodicCoreRestrictedPhysicalSourceTest_le {scale origin R : ℝ}
    (hscale : 0 < scale) (hR : 0 ≤ R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (S : Set PeriodicSourceIndex)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) :
    ‖periodicCoreRestrictedPhysicalSourceTest O hO S scale origin z t‖ ≤
      scale * Real.sqrt (360 * R) * ‖z (normalizedTime scale origin t)‖ := by
  let v := z (normalizedTime scale origin t)
  let B := ‖v‖ / (scale * Real.sqrt scale)
  let K := Real.sqrt (360 * R)
  have hscale3 : 0 < scale ^ 3 := pow_pos hscale _
  have hBsq : B ^ 2 = ‖v‖ ^ 2 / scale ^ 3 := by
    dsimp only [B]
    rw [div_pow, mul_pow, Real.sq_sqrt hscale.le]
    congr 1
  have hprofile := periodicCoreSourceProfile_energy_le hscale O v
  have hv : (1 : ℝ) ^ 3 * (∑ k ∈ O, ‖periodicCoreSourceProfile O scale v k‖ ^ 2) ≤ B ^ 2 := by
    simp only [one_pow, one_mul]
    rw [hBsq]
    apply (le_div_iff₀ hscale3).mpr
    simpa only [mul_comm] using hprofile
  have htest := norm_sq_periodicRestrictedConvectionSourceTest_le_of_output_band zero_lt_one
    (mul_nonneg hR hscale.le) O hO (periodicCoreSourceProfile O scale v) S
    (by simpa only [mul_one] using hhi) hv
  rw [hBsq] at htest
  have hKsq : K ^ 2 = 360 * R := Real.sq_sqrt (by positivity)
  have hbound : (scale * ‖periodicRestrictedConvectionSourceTest zero_lt_one O hO
      (periodicCoreSourceProfile O scale v) S‖) ^ 2 ≤ (K * ‖v‖) ^ 2 := by
    calc
      _ = scale ^ 2 * ‖periodicRestrictedConvectionSourceTest zero_lt_one O hO
          (periodicCoreSourceProfile O scale v) S‖ ^ 2 := by ring
      _ ≤ scale ^ 2 * (360 * (R * scale) * (‖v‖ ^ 2 / scale ^ 3)) :=
        mul_le_mul_of_nonneg_left htest (sq_nonneg _)
      _ = (K * ‖v‖) ^ 2 := by rw [mul_pow, hKsq]; field_simp [hscale.ne'] <;> ring
  have hn : scale * ‖periodicRestrictedConvectionSourceTest zero_lt_one O hO
      (periodicCoreSourceProfile O scale v) S‖ ≤ K * ‖v‖ :=
    le_of_sq_le_sq hbound (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  unfold periodicCoreRestrictedPhysicalSourceTest
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
  change scale ^ 2 * ‖periodicRestrictedConvectionSourceTest zero_lt_one O hO
      (periodicCoreSourceProfile O scale v) S‖ ≤ scale * K * ‖v‖
  nlinarith [mul_le_mul_of_nonneg_left hn hscale.le]

end NavierStokes
