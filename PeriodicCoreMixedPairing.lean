import PeriodicCoreMixedSource

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

theorem real_inner_periodicCoreMixedModes_eq_pairing (O : Finset WaveVector) (scale : ℝ)
    (a b : WaveVector → ComplexVelocity) (z : PeriodicCoreEnergySpace O) :
    ⟪periodicCoreEnergyTransport O scale ((-(scale⁻¹ ^ 2 • sectionProjectedConvection O a b))), z⟫_ℝ =
      (periodicBandPairing O (periodicCoreSourceProfile O scale z) (fullProjectedConvection a b)).re := by
  let w := modeValue O ((periodicCoreEnergyEquiv O).symm z)
  let B := fullProjectedConvection a b
  let d : ℝ := -(scale⁻¹ ^ 2)
  have hproject (k : WaveVector) : (∑ i : Fin 3, (starRingEnd ℂ) (lerayMode k (w k) i) * B k i) =
      ∑ i : Fin 3, (starRingEnd ℂ) (w k i) * B k i := by
    have hdiv : waveDot k (B k) = 0 := by
      dsimp only [B]
      rw [fullProjectedConvection_eq_leray, waveDot_lerayMode]
    have h := congrArg (starRingEnd ℂ) (sum_conj_mul_lerayMode_eq_of_solenoidal k (w k) (B k) hdiv)
    simpa only [map_sum, map_mul, Complex.conj_conj, mul_comm (B k _)] using h
  have hquad : periodicBandPairing O w (modeValue O ((-(scale⁻¹ ^ 2 • sectionProjectedConvection O a b)))) =
      (d : ℂ) * periodicBandPairing O w B := by
    unfold periodicBandPairing
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [modeValue_of_mem _ hk]
    apply Finset.sum_congr rfl
    intro i _
    change (starRingEnd ℂ) (w k i) * (-(scale⁻¹ ^ 2 • B k) i) = _
    simp only [Pi.smul_apply, Complex.real_smul, d, Complex.ofReal_neg]
    ring
  have hprofile : periodicBandPairing O (periodicCoreSourceProfile O scale z) B =
      ((Real.sqrt scale * d : ℝ) : ℂ) * periodicBandPairing O w B := by
    have hd : -(Real.sqrt scale * scale⁻¹ ^ 2) = Real.sqrt scale * d := by dsimp [d]; ring
    simp only [periodicBandPairing, periodicCoreSourceProfile, hd, Pi.smul_apply, smul_eq_mul,
      map_mul, Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum, hproject, w]
  rw [real_inner_comm, real_inner_periodicCoreEnergyTransport_eq_pairing, hquad, hprofile]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]

/-- The mixed core convection pairing is exactly the real part of the
    physical Fourier source against the independently filtered test. -/
theorem real_inner_periodicCoreMixedModes_eq_source {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u)
    {scale : ℝ} (hscale : 0 < scale) (O : Finset WaveVector) (hO : 0 ∉ O)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (z : PeriodicCoreEnergySpace O) :
    let x := periodicCoreEnergyEquiv O (fun k => velocityFourierCoeff u k)
    let a := modeValue O ((periodicCoreEnergyEquiv O).symm (P x))
    let b := modeValue O ((periodicCoreEnergyEquiv O).symm (Q x))
    ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O a b)), z⟫_ℝ =
      (⟪periodicCoreMixedSourceTest 1 O P Q (periodicCoreSourceProfile O scale z),
        normalizedFourierSource hu hper zero_lt_one⟫_ℂ).re := by
  intro x a b
  rw [real_inner_periodicCoreMixedModes_eq_pairing]
  exact congrArg Complex.re (inner_periodicCoreMixedSourceTest_normalizedFourierSource hu hper zero_lt_one
    O hO P Q (periodicCoreSourceProfile O scale z)
      (fun k _ => waveDot_periodicCoreSourceProfile O scale z k)).symm

end NavierStokes
