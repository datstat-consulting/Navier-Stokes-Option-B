import PeriodicAffineVelocityShellSampling
import PeriodicAffineTwoSeriesIntegral
import AffineOneForm

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private theorem compact_integrable_mul_left {f g : Space → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport f) : Integrable (fun x => f x * g x) := by
  apply (hf.mul hg).integrable_of_hasCompactSupport
  exact hc.of_isClosed_subset (isClosed_tsupport _)
    (closure_mono fun x hx hzero => hx (by change f x * g x = 0; rw [hzero, zero_mul]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Integrating a compact affine detector component transfers the velocity
    Fourier expansion to the sampled detector profile. -/
theorem integral_affineProfile_velocityComponent_eq_series
    (B : Space →L[ℝ] Space) (center : Space) {φ : Space → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (i : Fin 3) :
    let F (x : Space) : ℂ := φ x
    (∫ x, φ x * w (B x + center) i) =
      (∑' k : WaveVector, velocityFourierCoeff w k i * affineScalarFourierTest B center F k).re := by
  intro F
  let c (k : WaveVector) := velocityFourierCoeff w k i
  have hnorm : Summable (fun k => ‖velocityFourierCoeff w k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hc₁ : Summable (fun k => ‖c k‖) :=
    hnorm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_le_pi_norm (velocityFourierCoeff w k) i)
  have hFc : Continuous F := Complex.continuous_ofReal.comp hφ
  have hFcompact : HasCompactSupport F := hc.comp_left Complex.ofReal_zero
  have h := integral_affineProfile_mul_twoFourierSeries id (fun _ : Unit => (0 : WaveVector))
    B center hFc hFcompact (a := c) (b := fun _ => (1 : ℂ)) hc₁ (hasSum_fintype _).summable
  have hcharacter (x : Space) : (∑' _ : Unit, (1 : ℂ) * modeCharacter 0 x) = 1 := by
    simp [modeCharacter, modePhase_apply]
  have hs (y : Space) : (∑' k, c k * modeCharacter k y) = (w y i : ℂ) := by
    exact congrFun (velocityFourierSeries_initial hw y) i
  let eu : WaveVector ≃ WaveVector × Unit :=
    ⟨fun k => (k, ()), Prod.fst, fun _ => rfl, fun ⟨k, u⟩ => by cases u; rfl⟩
  have hpair : (∫ x, ((φ x * w (B x + center) i : ℝ) : ℂ)) =
      ∑' k : WaveVector × Unit, c k.1 * affineScalarFourierTest B center F k.1 := by
    simpa only [F, id_eq, hcharacter, mul_one, add_zero, hs, Complex.ofReal_mul] using h
  have hI : Integrable (fun x => φ x * w (B x + center) i) := compact_integrable_mul_left hφ
    ((continuous_apply i).comp (hw.1.continuous.comp (B.continuous.add continuous_const))) hc
  have hreal : (∫ x, φ x * w (B x + center) i) = (∫ x, ((φ x * w (B x + center) i : ℝ) : ℂ)).re := by
    have hI' : Integrable (fun x => ((φ x * w (B x + center) i : ℝ) : ℂ)) :=
      Complex.ofRealCLM.integrable_comp hI
    simpa only [Complex.ofReal_re] using integral_re (𝕜 := ℂ) hI'
  rw [hreal, hpair]
  exact congrArg Complex.re (eu.tsum_eq (fun k => c k.1 * affineScalarFourierTest B center F k.1)).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- A shell velocity detector with one-cell support tests the uncut
    affine velocity with a gradient-energy bound at the root scale. -/
theorem sq_integral_affineShellVelocityWork_le_gradient
    {scale : ℝ} (hscale : 1 ≤ scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner cell : Space) {Φ : Space → Space} (hΦ : Continuous Φ) (hc : HasCompactSupport Φ)
    (hsupport : tsupport Φ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)})
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (hmean : velocityFourierCoeff w 0 = 0) :
    let φ (i : Fin 3) (x : Space) := e (Φ x) i
    let Z := ∑ i : Fin 3, (2 * (∫ x, ‖φ i x‖) ^ 2 + ∫ x, ‖φ i x‖ ^ 2)
    (∫ x, dotVelocity (Φ x) (scale⁻¹ • spatialTranspose e.toContinuousLinearMap
      (w (affinePosition scale center e x)))) ^ 2 ≤
      3 * Z * (scale⁻¹ * cellIntegral cell (gradientSquared w)) := by
  intro φ Z
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let a (i : Fin 3) := ∫ x, φ i x * w (B x + center) i
  let E := cellIntegral cell (gradientSquared w)
  have hl : 0 < scale := zero_lt_one.trans_le hscale
  have hφ (i : Fin 3) : Continuous (φ i) := (continuous_apply i).comp (e.continuous.comp hΦ)
  have hφsupp (i : Fin 3) : tsupport (φ i) ⊆ tsupport Φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hx'
    exact hx (by simp [φ, image_eq_zero_of_notMem_tsupport hx'])
  have hφc (i : Fin 3) : HasCompactSupport (φ i) := hc.of_isClosed_subset (isClosed_tsupport _) (hφsupp i)
  have hI (i : Fin 3) : Integrable (fun x => φ i x * w (B x + center) i) :=
    compact_integrable_mul_left (hφ i)
      ((continuous_apply i).comp (hw.1.continuous.comp (B.continuous.add continuous_const))) (hφc i)
  have hpoint (i : Fin 3) : a i ^ 2 ≤ scale * (2 * (∫ x, ‖φ i x‖) ^ 2 + ∫ x, ‖φ i x‖ ^ 2) * E := by
    let Q (x : Space) : ℂ := φ i x
    have hQsup : tsupport Q ⊆ tsupport Φ := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      by_contra hx'
      exact hx (by simp [Q, φ, image_eq_zero_of_notMem_tsupport hx'])
    have hpair := integral_affineProfile_velocityComponent_eq_series B center (hφ i) (hφc i) hw i
    have hb := norm_sq_tsum_affineShellVelocityComponent_le_gradient hscale e hdet center corner cell (F := Q)
      (Complex.continuous_ofReal.comp (hφ i)) (hQsup.trans hsupport) hw hmean i
    dsimp only at hpair hb
    rw [show a i = _ from hpair, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
      (by simpa only [Q, Complex.norm_real] using hb)
  have hdot (x : Space) : dotVelocity (Φ x) (scale⁻¹ • spatialTranspose e.toContinuousLinearMap
      (w (affinePosition scale center e x))) = scale⁻¹ * ∑ i : Fin 3, φ i x * w (B x + center) i := by
    have hcomm (v w : Space) : dotVelocity v w = dotVelocity w v := by simp only [dotVelocity, mul_comm]
    have hsmul (r : ℝ) (v w : Space) : dotVelocity (r • v) w = r * dotVelocity v w := by
      simp [dotVelocity, ← Finset.mul_sum, mul_assoc]
    rw [hcomm (Φ x), hsmul, dotVelocity_spatialTranspose, hcomm (w (affinePosition scale center e x))]
    rfl
  simp_rw [hdot]
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hI i), mul_pow]
  change scale⁻¹ ^ 2 * (∑ i, a i) ^ 2 ≤ 3 * Z * (scale⁻¹ * E)
  have hCS : (∑ i, a i) ^ 2 ≤ 3 * ∑ i, a i ^ 2 := by
    simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) a (fun _ => (1 : ℝ))
  have hsum : (∑ i, a i ^ 2) ≤ scale * Z * E := by
    calc
      _ ≤ ∑ i : Fin 3, scale * (2 * (∫ x, ‖φ i x‖) ^ 2 + ∫ x, ‖φ i x‖ ^ 2) * E :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  calc
    _ ≤ scale⁻¹ ^ 2 * (3 * (scale * Z * E)) := mul_le_mul_of_nonneg_left
      (hCS.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))) (sq_nonneg _)
    _ = _ := by field_simp [hl.ne']

end NavierStokes
