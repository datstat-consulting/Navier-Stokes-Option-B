import PeriodicAffineHighDerivativeKernel
import AffineCompactSupportL1L2

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The derivative profile is pointwise controlled by the chart test's
    full spatial derivative. -/
theorem norm_affineHighDerivativeProfile_le
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (Ψ : Space → Space) (j i : Fin 3) (y : Space) :
    ‖affineHighDerivativeProfile scale e Ψ j i y‖ ≤
      (3 * ‖scale⁻¹ • e.symm (basis j)‖ *
        ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)‖) * ‖fderiv ℝ Ψ y‖ := by
  let v := scale⁻¹ • e.symm (basis j)
  let w := spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)
  change ‖(dotVelocity (fderiv ℝ Ψ y v) w : ℂ)‖ ≤ (3 * ‖v‖ * ‖w‖) * ‖fderiv ℝ Ψ y‖
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 3 * (‖fderiv ℝ Ψ y v‖ * ‖w‖) := abs_dotVelocity_le _ _
    _ ≤ 3 * ((‖fderiv ℝ Ψ y‖ * ‖v‖) * ‖w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((fderiv ℝ Ψ y).le_opNorm v) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- Compact support converts the affine kernel bound to the test's spatial
    H¹ energy. The frame factors and support volume are explicit. -/
theorem exists_affineHighDerivativeKernel_spatialEnergy_bound
    {scale σ : ℝ} (hscale : 1 ≤ scale) (hσ : 0 < σ) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Set Space) (hK : IsCompact K) (hKm : MeasurableSet K) (hΨK : tsupport Ψ ⊆ K)
    (S : Set WaveVector) (j i : Fin 3) :
    let H := affineHighDerivativeKernel scale e center Ψ S j i
    let C := 3 * ‖scale⁻¹ • e.symm (basis j)‖ *
      ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)‖
    ∃ hkernel : Summable (periodicSourceKernelWeight H),
      ‖periodicSourceTest hσ H hkernel‖ ^ 2 ≤
        360 * σ ^ 2 * scale ^ 2 * (2 * (volume K).toReal + 1) * C ^ 2 *
          ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := by
  intro H C
  let F := affineHighDerivativeProfile scale e Ψ j i
  let V := (volume K).toReal
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hF : Continuous F := continuous_affineHighDerivativeProfile scale e hΨ j i
  have hFK : tsupport F ⊆ K := (tsupport_affineHighDerivativeProfile_subset scale e Ψ j i).trans hΨK
  have hFc : HasCompactSupport F := hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_affineHighDerivativeProfile_subset scale e Ψ j i)
  have hFint : Integrable (fun y => ‖F y‖ ^ 2) := by
    apply (hF.norm.pow 2).integrable_of_hasCompactSupport
    apply hFc.mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hDint : Integrable (fun y => ‖fderiv ℝ Ψ y‖ ^ 2) := by
    apply ((hΨ.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    apply (hc.fderiv ℝ).mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hL1 : (∫ y, ‖F y‖) ^ 2 ≤ V * ∫ y, ‖F y‖ ^ 2 :=
    sq_integral_norm_le_support_volume_mul_integral_sq hF hK hKm hFK
  have hL2 : (∫ y, ‖F y‖ ^ 2) ≤ C ^ 2 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono hFint (hDint.const_mul _)
    intro y
    have h := norm_affineHighDerivativeProfile_le scale e Ψ j i y
    have h' : ‖F y‖ ≤ C * ‖fderiv ℝ Ψ y‖ := h
    calc
      _ ≤ (C * ‖fderiv ℝ Ψ y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
      _ = _ := by ring
  have hL1' := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ 2 * scale ^ 2 by positivity)
  have hnormF : 0 ≤ ∫ y, ‖F y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hfactor : 0 ≤ scale ^ 2 * (2 * V + 1) := by positivity
  have hcomb : 2 * scale ^ 2 * (∫ y, ‖F y‖) ^ 2 + scale ^ 2 * ∫ y, ‖F y‖ ^ 2 ≤
      scale ^ 2 * (2 * V + 1) * (C ^ 2 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) := by
    calc
      _ ≤ scale ^ 2 * (2 * V + 1) * ∫ y, ‖F y‖ ^ 2 := by nlinarith only [hL1']
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 hfactor
  obtain ⟨hkernel, htest⟩ := exists_affineHighDerivativeKernel_source_bound hscale hσ e hdet center corner hΨ hc hcore S j i
  refine ⟨hkernel, ?_⟩
  calc
    _ ≤ 360 * σ ^ 2 * (2 * scale ^ 2 * (∫ y, ‖F y‖) ^ 2 + scale ^ 2 * ∫ y, ‖F y‖ ^ 2) := htest
    _ ≤ 360 * σ ^ 2 * (scale ^ 2 * (2 * V + 1) * (C ^ 2 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = _ := by ring

end NavierStokes
