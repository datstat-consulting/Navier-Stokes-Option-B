import PeriodicAffineHighDerivativeKernel
import FourierSynthesis

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private theorem affineScalarFourierTest_fderiv_apply
    (B : Space →L[ℝ] Space) (center d : Space) {f : Space → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (k : WaveVector) :
    affineScalarFourierTest B center (fun y => fderiv ℝ f y d) k =
      -(modePhase k (B d)) * affineScalarFourierTest B center f k := by
  let g (y : Space) := modeCharacter k (B y + center)
  let c := modePhase k (B d)
  have hchar : ContDiff ℝ 1 (modeCharacter k) := (smooth_modeCharacter k).of_le (by simp)
  have hg : ContDiff ℝ 1 g := hchar.comp (B.contDiff.add contDiff_const)
  have hd (y : Space) : fderiv ℝ g y d = c * g y := by
    have hPos : HasFDerivAt (fun x : Space => B x + center) B y := B.hasFDerivAt.add_const center
    have h := (hasFDerivAt_modeCharacter k (B y + center)).comp y hPos
    change HasFDerivAt g ((g y • modePhase k).comp B) y at h
    rw [h.fderiv]
    change g y * c = c * g y
    exact mul_comm _ _
  have hfd : Continuous (fun y => fderiv ℝ f y d) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgd : Continuous (fun y => fderiv ℝ g y d) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ : Integrable (fun y => fderiv ℝ f y d * g y) :=
    (hfd.mul hg.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ d).mul_right)
  have h₂ : Integrable (fun y => f y * fderiv ℝ g y d) :=
    (hf.continuous.mul hgd).integrable_of_hasCompactSupport hc.mul_right
  have hfg : Integrable (fun y => f y * g y) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  have hIBP := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℂ) h₁ h₂ hfg (fun y _ => hf.differentiable one_ne_zero y)
    (fun y _ => hg.differentiable one_ne_zero y)
  change (∫ y, f y * fderiv ℝ g y d) = -∫ y, fderiv ℝ f y d * g y at hIBP
  have hMul : (∫ y, f y * fderiv ℝ g y d) = c * affineScalarFourierTest B center f k := by
    change (∫ y, f y * fderiv ℝ g y d) = c * (∫ y, f y * g y)
    calc
      _ = ∫ y, c * (f y * g y) :=
        integral_congr_ae (Eventually.of_forall fun y => by rw [hd]; ring)
      _ = _ := integral_const_mul _ _
  change (∫ y, fderiv ℝ f y d * g y) = -c * affineScalarFourierTest B center f k
  rw [hMul] at hIBP
  have hneg := congrArg (fun z : ℂ => -z) hIBP
  simpa only [neg_neg, neg_mul] using hneg.symm

/-- The actual chart test sampled at the output frequency before taking
    a derivative. Conjugation uses the convention of periodic convection
    work, with the test in the first slot of the complex inner product. -/
noncomputable def affineHighOutputReceiver (scale : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (k : WaveVector) : ComplexVelocity :=
  fun i => star ((↑(scale⁻¹ ^ 2) : ℂ) * affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
    (fun y => (((scale⁻¹ • e.toContinuousLinearMap) (Ψ y)) i : ℂ)) k)

set_option maxHeartbeats 1350000 in
/-- The affine high derivative kernel factors through the actual output
    receiver at the sum frequency. Its derivative multiplier acts on the
    advecting component and its sign is the convection-work sign. -/
theorem affineScalarFourierTest_affineHighDerivativeProfile_eq_receiver
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (k : WaveVector) (j i : Fin 3) :
    affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
      (affineHighDerivativeProfile scale e Ψ j i) k =
      -(frequencyUnit * (k j : ℂ)) * star (affineHighOutputReceiver scale e center Ψ k i) := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let d := scale⁻¹ • e.symm (basis j)
  let L : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp B)
  let f (y : Space) : ℂ := L (Ψ y)
  have hf : ContDiff ℝ 1 f := L.contDiff.comp hΨ
  have hfc : HasCompactSupport f := hc.comp_left (map_zero L)
  have hD : affineHighDerivativeProfile scale e Ψ j i = fun y => fderiv ℝ f y d := by
    funext y
    have h : HasFDerivAt f (L.comp (fderiv ℝ Ψ y)) y :=
      L.hasFDerivAt.comp y (hΨ.differentiable one_ne_zero y).hasFDerivAt
    rw [h.fderiv]
    change (dotVelocity (fderiv ℝ Ψ y d) (spatialTranspose B (basis i)) : ℂ) = (B (fderiv ℝ Ψ y d) i : ℂ)
    rw [show dotVelocity (fderiv ℝ Ψ y d) (spatialTranspose B (basis i)) =
        dotVelocity (spatialTranspose B (basis i)) (fderiv ℝ Ψ y d) by simp only [dotVelocity, mul_comm],
      dotVelocity_spatialTranspose]
    congr 1
    simp [dotVelocity, basis, Pi.single_apply, Finset.sum_ite_eq']
  have hBd : B d = scale⁻¹ ^ 2 • basis j := by
    change scale⁻¹ • e (scale⁻¹ • e.symm (basis j)) = _
    rw [map_smul, e.apply_symm_apply, smul_smul, ← pow_two]
  have hb : modePhase k (B d) = (scale⁻¹ ^ 2 : ℝ) • (frequencyUnit * (k j : ℂ)) := by
    rw [hBd, map_smul, modePhase_basis]
  rw [hD]
  change affineScalarFourierTest B center (fun y => fderiv ℝ f y d) k = _
  rw [affineScalarFourierTest_fderiv_apply B center d hf hfc k, hb]
  simp only [affineHighOutputReceiver, star_star, Complex.real_smul]
  change -((↑(scale⁻¹ ^ 2) : ℂ) * (frequencyUnit * (k j : ℂ))) * affineScalarFourierTest B center f k =
    -(frequencyUnit * (k j : ℂ)) * ((↑(scale⁻¹ ^ 2) : ℂ) * affineScalarFourierTest B center f k)
  ring

end NavierStokes
