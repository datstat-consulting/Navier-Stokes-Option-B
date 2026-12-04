import PeriodicCoreUnfilteredSource
import PeriodicCoreSourceContinuity
import PeriodicAffineIntegratedSourceBound

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The full unfiltered convection test in physical time, including the
    parabolic clock factor. -/
noncomputable def periodicCoreFullPhysicalSourceTest
    (O : Finset WaveVector) (hO : 0 ∉ O) (scale origin : ℝ)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) : PhysicalPeriodicSource :=
  let τ := normalizedTime scale origin t
  ((scale : ℂ) ^ 2) • periodicFullConvectionSourceTest zero_lt_one O hO
    (periodicCoreSourceProfile O scale (z τ))

/-- A continuous normalized detector gives a continuous physical test. -/
theorem continuousOn_periodicCoreFullPhysicalSourceTest
    {I J : Set ℝ} (O : Finset WaveVector) (hO : 0 ∉ O) (scale origin : ℝ)
    (z : ℝ → PeriodicCoreEnergySpace O)
    (hclock : MapsTo (normalizedTime scale origin) J I) (hz : ContinuousOn z I) :
    ContinuousOn (periodicCoreFullPhysicalSourceTest O hO scale origin z) J := by
  have htest : ContinuousOn (fun t => periodicFullConvectionSourceTest zero_lt_one O hO
      (periodicCoreSourceProfile O scale (z t))) I :=
    continuousOn_periodicFullConvectionSourceTest zero_lt_one O hO
      (fun k _ => continuousOn_periodicCoreSourceProfile O scale hz k)
  have hclockc : ContinuousOn (normalizedTime scale origin) J := by
    unfold normalizedTime
    fun_prop
  exact (htest.comp hclockc hclock).const_smul _

/-- The full-source physical pairing is the normalized unfiltered
    convection pairing on the corresponding interval. -/
theorem SolvesOn.integral_periodicCoreFullPhysicalSource_eq_unfiltered
    {T ν scale origin start finish : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hstart : 0 ≤ start) (hinterval : start ≤ finish) (hfinish : finish < T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (z : ℝ → PeriodicCoreEnergySpace O) :
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    (∫ t in Ioc start finish,
      (⟪periodicCoreFullPhysicalSourceTest O hO scale origin z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    ∫ τ in Ioc (normalizedTime scale origin start) (normalizedTime scale origin finish),
      ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c τ) (c τ))), z τ⟫_ℝ := by
  intro c
  let W (τ : ℝ) := ⟪periodicCoreEnergyTransport O scale
    (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c τ) (c τ))), z τ⟫_ℝ
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc start finish),
      (⟪periodicCoreFullPhysicalSourceTest O hO scale origin z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with t ht
    have htreg : t ∈ Ico 0 T := ⟨hstart.trans ht.1.le, ht.2.trans_lt hfinish⟩
    have hclock : physicalTime scale origin (normalizedTime scale origin t) = t :=
      physicalTime_normalizedTime hscale.ne' origin t
    have ht₁ : physicalTime 1 0 t ∈ Ico 0 T := by simpa [physicalTime] using htreg
    have hpair := hu.inner_periodicFullConvectionSourceTest_normalizedFourierSourceAt
      hν hmean zero_lt_one ht₁ O hO (periodicCoreSourceProfile O scale (z (normalizedTime scale origin t)))
        (fun k _ => waveDot_periodicCoreSourceProfile O scale (z (normalizedTime scale origin t)) k)
    change (⟪((scale : ℂ) ^ 2) • _, _⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t)
    rw [inner_smul_left, map_pow, Complex.conj_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    dsimp only [W, c]
    rw [hclock, real_inner_periodicCoreMixedModes_eq_pairing, periodicBandPairing_eq_inner]
    simpa only [physicalTime, inv_one, one_pow, one_mul, add_zero] using congrArg (scale ^ 2 * ·) (congrArg Complex.re hpair)
  exact (integral_congr_ae hpoint).trans (integral_normalizedTime_pullback_real hscale hinterval W)

/-- The physical full-source test carries one root-scale factor and is
    controlled by the normalized adjoint norm. -/
theorem norm_periodicCoreFullPhysicalSourceTest_le {scale origin R : ℝ}
    (hscale : 0 < scale) (hR : 0 ≤ R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) :
    ‖periodicCoreFullPhysicalSourceTest O hO scale origin z t‖ ≤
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
  have htest := norm_sq_periodicFullConvectionSourceTest_le_of_output_band zero_lt_one
    (mul_nonneg hR hscale.le) O hO (periodicCoreSourceProfile O scale v)
    (by simpa only [mul_one] using hhi) hv
  rw [hBsq] at htest
  have hKsq : K ^ 2 = 360 * R := Real.sq_sqrt (by positivity)
  have hbound : (scale * ‖periodicFullConvectionSourceTest zero_lt_one O hO (periodicCoreSourceProfile O scale v)‖) ^ 2 ≤
      (K * ‖v‖) ^ 2 := by
    calc
      _ = scale ^ 2 * ‖periodicFullConvectionSourceTest zero_lt_one O hO (periodicCoreSourceProfile O scale v)‖ ^ 2 := by ring
      _ ≤ scale ^ 2 * (360 * (R * scale) * (‖v‖ ^ 2 / scale ^ 3)) :=
        mul_le_mul_of_nonneg_left htest (sq_nonneg _)
      _ = (K * ‖v‖) ^ 2 := by rw [mul_pow, hKsq]; field_simp [hscale.ne'] <;> ring
  have hn : scale * ‖periodicFullConvectionSourceTest zero_lt_one O hO (periodicCoreSourceProfile O scale v)‖ ≤ K * ‖v‖ :=
    le_of_sq_le_sq hbound (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  unfold periodicCoreFullPhysicalSourceTest
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
  change scale ^ 2 * ‖periodicFullConvectionSourceTest zero_lt_one O hO (periodicCoreSourceProfile O scale v)‖ ≤
    scale * K * ‖v‖
  nlinarith [mul_le_mul_of_nonneg_left hn hscale.le]

end NavierStokes
