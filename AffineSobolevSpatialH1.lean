import AffineFourierSobolevGradient
import AffineC1FourierGradient
import PeriodicAffineIntegratedH1Bound

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- Reconstruct a spatial derivative from its Euclidean tensor. -/
noncomputable def affineH1TensorReconstruction : SpatialGradientTensor →L[ℝ] (Space →L[ℝ] Space) :=
  ∑ k : Fin 3 × Fin 3,
    ((ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).toContinuousLinearMap).smulRight
      ((ContinuousLinearMap.proj k.1 : Space →L[ℝ] ℝ).smulRight (basis k.2))

theorem affineH1TensorReconstruction_tensor (D : Space →L[ℝ] Space) :
    affineH1TensorReconstruction (spatialGradientTensor D) = D := by
  ext x j
  have hx : (∑ i : Fin 3, x i • basis i) = x := by
    ext k
    simp [basis, Pi.single_apply, Finset.sum_apply]
  simp only [affineH1TensorReconstruction, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ k : Fin 3,
    (spatialGradientTensor D).ofLp (i, k) * (x i * basis k j)) = D x j
  simp only [spatialGradientTensor_apply]
  conv_rhs => rw [← hx, map_sum]
  simp [basis, Pi.single_apply, Finset.sum_apply, mul_comm]

/-- Recover the real vector from its complex Euclidean coordinates. -/
noncomputable def affineH1RealCoordinates : C³ →L[ℝ] Space :=
  ({ toFun := fun z i => (z.ofLp i).re
     map_add' := fun z y => funext fun i => Complex.add_re (z.ofLp i) (y.ofLp i)
     map_smul' := fun a z => funext fun i => Complex.reCLM.map_smul a (z.ofLp i) } :
       C³ →ₗ[ℝ] Space).toContinuousLinearMap

theorem affineH1RealCoordinates_complex (v : Space) :
    affineH1RealCoordinates (complexAffineVelocity v) = v := by
  funext i
  rfl

/-- The norm conversion constant between real affine coordinates and the
    complex Euclidean Bessel convention. -/
noncomputable def affineH1FourierConstant : ℝ :=
  ‖affineH1RealCoordinates‖ ^ 2 + ‖affineH1TensorReconstruction‖ ^ 2 * (2 * Real.pi) ^ 2

set_option maxHeartbeats 10000000 in
/-- A C¹ compactly supported test has spatial H¹ energy controlled by
    its order-at-least-one Fourier–Sobolev coordinate. -/
theorem affineTestSpatialH1Energy_le_fourierSobolev
    {s : ℝ} (hs : 1 ≤ s) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ)
    (hΨc : HasCompactSupport Ψ) {u z : AffinePacketVectorL2}
    (hrep : ∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ (chart x)))
    (hz : RepresentsFourierSobolev s u z) :
    affineTestSpatialH1Energy Ψ ≤ affineH1FourierConstant * ‖z‖ ^ 2 := by
  have hgrad := hz.radialGradient_bound hs
  have hgradEq := integrable_and_integral_gradientTensor_eq_radialFourierGradient_C1 hΨ hrep hgrad.1
  have hDint : Integrable (fun x => ‖fderiv ℝ Ψ x‖ ^ 2) volume := by
    apply (hΨ.continuous_fderiv one_ne_zero |>.norm.pow 2).integrable_of_hasCompactSupport
    apply (hΨc.fderiv (𝕜 := ℝ)).mono'
    intro x hx
    by_contra hn
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hUint : Integrable (fun x => ‖Ψ x‖ ^ 2) volume := by
    apply (hΨ.continuous.norm.pow 2).integrable_of_hasCompactSupport
    apply hΨc.mono'
    intro x hx
    by_contra hn
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hgradInt : Integrable (fun x => ‖spatialGradientTensor (fderiv ℝ Ψ x)‖ ^ 2) volume := by
    exact hgradEq.1
  have hgradIntegral : (∫ x, ‖spatialGradientTensor (fderiv ℝ Ψ x)‖ ^ 2) =
      ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2 := by
    exact hgradEq.2
  have hD : (∫ x, ‖fderiv ℝ Ψ x‖ ^ 2) ≤
      ‖affineH1TensorReconstruction‖ ^ 2 * ((2 * Real.pi) ^ 2 * ‖z‖ ^ 2) := by
    calc
      _ ≤ ∫ x, ‖affineH1TensorReconstruction‖ ^ 2 *
          ‖spatialGradientTensor (fderiv ℝ Ψ x)‖ ^ 2 :=
        integral_mono hDint (hgradInt.const_mul _) (fun x => by
          have h := affineH1TensorReconstruction.le_opNorm (spatialGradientTensor (fderiv ℝ Ψ x))
          rw [affineH1TensorReconstruction_tensor] at h
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2)
      _ = ‖affineH1TensorReconstruction‖ ^ 2 * ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2 := by
        rw [integral_const_mul, hgradIntegral]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgrad.2 (sq_nonneg _)
  have hchart : MeasurePreserving (chart : V → Space) volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hUcomp : Integrable (fun x : V => ‖Ψ (chart x)‖ ^ 2) volume :=
    (hchart.integrable_comp_emb chart.toHomeomorph.measurableEmbedding).mpr hUint
  have huInt : Integrable (fun x : V => ‖u x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hU : (∫ x, ‖Ψ x‖ ^ 2) ≤ ‖affineH1RealCoordinates‖ ^ 2 * ‖z‖ ^ 2 := by
    have h := integral_mono_ae hUcomp (huInt.const_mul (‖affineH1RealCoordinates‖ ^ 2)) (by
      filter_upwards [hrep] with x hx
      have h' := affineH1RealCoordinates.le_opNorm (u x)
      have hr : affineH1RealCoordinates (u x) = Ψ (chart x) := by
        rw [hx, affineH1RealCoordinates_complex]
      rw [hr] at h'
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h' 2)
    change (∫ x : V, (fun y : Space => ‖Ψ y‖ ^ 2) (chart x)) ≤ _ at h
    rw [hchart.integral_comp chart.toHomeomorph.measurableEmbedding (fun y : Space => ‖Ψ y‖ ^ 2),
      integral_const_mul, integral_sq_norm_lp_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hz.norm_sq_le (by linarith)) (sq_nonneg _))
  dsimp only [affineTestSpatialH1Energy, affineH1FourierConstant]
  nlinarith

end NavierStokes
