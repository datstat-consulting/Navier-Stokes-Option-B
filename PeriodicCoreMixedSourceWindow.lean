import PeriodicCoreMixedPairing
import PeriodicCorePhysicalMixedSource
import PeriodicAffineIntegratedSourceBound

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The physical-time mixed source pairing is the normalized-time mixed
    convection pairing on the same interval. -/
theorem SolvesOn.integral_periodicCorePhysicalMixedSource_eq_mixedModes
    {T ν scale origin start finish : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale)
    (hstart : 0 ≤ start) (hinterval : start ≤ finish) (hfinish : finish < T)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (P Q : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (z : ℝ → PeriodicCoreEnergySpace O) :
    let x (τ : ℝ) := periodicCoreEnergyEquiv O (fun k => velocityFourierCoeff (fun y => u (y, physicalTime scale origin τ)) k)
    let a (τ : ℝ) := modeValue O ((periodicCoreEnergyEquiv O).symm (P τ (x τ)))
    let b (τ : ℝ) := modeValue O ((periodicCoreEnergyEquiv O).symm (Q τ (x τ)))
    (∫ t in Ioc start finish,
      (⟪periodicCorePhysicalMixedSourceTest O scale origin P Q z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    ∫ τ in Ioc (normalizedTime scale origin start) (normalizedTime scale origin finish),
      ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (a τ) (b τ))), z τ⟫_ℝ := by
  intro x a b
  let W (τ : ℝ) := ⟪periodicCoreEnergyTransport O scale
    (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (a τ) (b τ))), z τ⟫_ℝ
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc start finish),
      (⟪periodicCorePhysicalMixedSourceTest O scale origin P Q z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with t ht
    have htreg : t ∈ Ico 0 T := ⟨hstart.trans ht.1.le, ht.2.trans_lt hfinish⟩
    have hclock : physicalTime scale origin (normalizedTime scale origin t) = t :=
      physicalTime_normalizedTime hscale.ne' origin t
    have hw := hu.smoothPeriodicSolenoidal_slice htreg
    have hpair := real_inner_periodicCoreMixedModes_eq_source hw.1 hw.2.1 hscale O hO
      (P (normalizedTime scale origin t)) (Q (normalizedTime scale origin t)) (z (normalizedTime scale origin t))
    have ht₁ : physicalTime 1 0 t ∈ Ico 0 T := by simpa [physicalTime] using htreg
    change (⟪((scale : ℂ) ^ 2) • _, _⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t)
    rw [inner_smul_left, map_pow, Complex.conj_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, normalizedFourierSourceAt, dif_pos ht₁]
    dsimp only [W, a, b, x]
    rw [hclock]
    simpa only [physicalTime, inv_one, one_pow, one_mul, add_zero] using
      congrArg (scale ^ 2 * ·) hpair.symm
  exact (integral_congr_ae hpoint).trans (integral_normalizedTime_pullback_real hscale hinterval W)

end NavierStokes
