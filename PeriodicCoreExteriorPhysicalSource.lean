import PeriodicCoreExteriorSource
import PeriodicCoreRestrictedPhysicalSource

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The first exterior residual transposes exactly to the physical source
    on any regular time interval. -/
theorem SolvesOn.integral_periodicCoreExteriorSixPhysicalSource_eq_residual
    {T ν scale origin start finish : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hstart : 0 ≤ start) (hinterval : start ≤ finish) (hfinish : finish < T)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) :
    let S : Set PeriodicSourceIndex := {j | j.1.1 ∉ O}
    let y (τ : ℝ) := (periodicCoreEnergyMap O (P τ)).adjoint (z τ)
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    (∫ t in Ioc start finish,
      (⟪periodicCoreRestrictedPhysicalSourceTest O hO S scale origin y t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    ∫ τ in Ioc (normalizedTime scale origin start) (normalizedTime scale origin finish),
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 6), z τ⟫_ℝ := by
  intro S y c
  let W (τ : ℝ) := ⟪periodicCoreEnergyTransport O scale
    (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 6), z τ⟫_ℝ
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc start finish),
      (⟪periodicCoreRestrictedPhysicalSourceTest O hO S scale origin y t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with t ht
    have htreg : t ∈ Ico 0 T := ⟨hstart.trans ht.1.le, ht.2.trans_lt hfinish⟩
    have hclock : physicalTime scale origin (normalizedTime scale origin t) = t :=
      physicalTime_normalizedTime hscale.ne' origin t
    have ht₁ : physicalTime 1 0 t ∈ Ico 0 T := by simpa [physicalTime] using htreg
    have hzero := (hu.velocityFourierCoeff_zero_eq_initial hν htreg).trans hmean
    have hpair := real_inner_periodicCoreResidual_six_eq_source (hu.smoothPeriodicSolenoidal_slice htreg) hzero
      ν scale O hO (P (normalizedTime scale origin t)) (P' (normalizedTime scale origin t))
      (z (normalizedTime scale origin t))
    change (⟪((scale : ℂ) ^ 2) • _, _⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t)
    rw [inner_smul_left, map_pow, Complex.conj_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [normalizedFourierSourceAt, dif_pos ht₁]
    dsimp only [W, c]
    rw [hclock]
    simpa only [physicalTime, inv_one, one_pow, one_mul, add_zero, S, y] using
      congrArg (scale ^ 2 * ·) hpair.symm
  exact (integral_congr_ae hpoint).trans (integral_normalizedTime_pullback_real hscale hinterval W)

/-- The second exterior residual transposes exactly to the physical source
    on any regular time interval. -/
theorem SolvesOn.integral_periodicCoreExteriorSevenPhysicalSource_eq_residual
    {T ν scale origin start finish : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hstart : 0 ≤ start) (hinterval : start ≤ finish) (hfinish : finish < T)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) :
    let S : Set PeriodicSourceIndex := {j | j.1.1 ∈ O ∧ j.2.1 ∉ O}
    let y (τ : ℝ) := (periodicCoreEnergyMap O (P τ)).adjoint (z τ)
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    (∫ t in Ioc start finish,
      (⟪periodicCoreRestrictedPhysicalSourceTest O hO S scale origin y t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    ∫ τ in Ioc (normalizedTime scale origin start) (normalizedTime scale origin finish),
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 7), z τ⟫_ℝ := by
  intro S y c
  let W (τ : ℝ) := ⟪periodicCoreEnergyTransport O scale
    (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 7), z τ⟫_ℝ
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc start finish),
      (⟪periodicCoreRestrictedPhysicalSourceTest O hO S scale origin y t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with t ht
    have htreg : t ∈ Ico 0 T := ⟨hstart.trans ht.1.le, ht.2.trans_lt hfinish⟩
    have hclock : physicalTime scale origin (normalizedTime scale origin t) = t :=
      physicalTime_normalizedTime hscale.ne' origin t
    have ht₁ : physicalTime 1 0 t ∈ Ico 0 T := by simpa [physicalTime] using htreg
    have hzero := (hu.velocityFourierCoeff_zero_eq_initial hν htreg).trans hmean
    have hpair := real_inner_periodicCoreResidual_seven_eq_source (hu.smoothPeriodicSolenoidal_slice htreg) hzero
      ν scale O hO (P (normalizedTime scale origin t)) (P' (normalizedTime scale origin t))
      (z (normalizedTime scale origin t))
    change (⟪((scale : ℂ) ^ 2) • _, _⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t)
    rw [inner_smul_left, map_pow, Complex.conj_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [normalizedFourierSourceAt, dif_pos ht₁]
    dsimp only [W, c]
    rw [hclock]
    simpa only [physicalTime, inv_one, one_pow, one_mul, add_zero, S, y] using
      congrArg (scale ^ 2 * ·) hpair.symm
  exact (integral_congr_ae hpoint).trans (integral_normalizedTime_pullback_real hscale hinterval W)

end NavierStokes
