import AffineCompactGradientSupBound
import PeriodicAffineHighKernelBundleBound
import PeriodicAffineHighDerivativeFrameBound
import PeriodicAffineHighKernelBundleGeneral

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A pointwise gradient bound gives a scale-uniform bound for the full
    high-input source bundle, with its first-input support retained. -/
theorem exists_affineSelectedHighBundle_scaledGradient_bound
    {scale E lower D U : ℝ} (hscale : 1 ≤ scale) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hU : 0 ≤ U)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Set Space) (hK : IsCompact K) (hKm : MeasurableSet K) (hΨK : tsupport Ψ ⊆ K)
    (hgrad : ∀ y, ‖fderiv ℝ Ψ y‖ ≤ D * U)
    (S : Set WaveVector) (hS : ∀ n ∈ S, lower ≤ frequencyMagnitude n)
    (I : Finset (Fin 3 × Fin 3)) :
    let V := (volume K).toReal
    let C := 360 * (2 * V + 1) * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 * V * D ^ 2
    ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center Ψ S j i)),
      let G : PhysicalPeriodicSource := ∑ q ∈ I, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel scale e center Ψ S q.1 q.2) (hk q.1 q.2)
      scale ^ 2 * ‖G‖ ^ 2 ≤ (I.card : ℝ) ^ 2 * C * U ^ 2 ∧
      ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower → physicalPeriodicSourceBasis.repr G m = 0 := by
  classical
  intro V C
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hgradInt : (∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) ≤ V * (D * U) ^ 2 :=
    integral_sq_fderiv_le_support_volume hΨ hc K hK hKm hΨK (mul_nonneg hD hU) hgrad
  have hgradNonneg : 0 ≤ ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hsingle (j i : Fin 3) := exists_affineHighDerivativeKernel_spatialEnergy_bound
    hscale zero_lt_one e hdet center corner hΨ hc hcore K hK hKm hΨK S j i
  choose hk hbound using hsingle
  refine ⟨hk, ?_⟩
  let G (q : Fin 3 × Fin 3) : PhysicalPeriodicSource := periodicSourceTest zero_lt_one
    (affineHighDerivativeKernel scale e center Ψ S q.1 q.2) (hk q.1 q.2)
  have hpoint (q : Fin 3 × Fin 3) (_hq : q ∈ I) : scale ^ 2 * ‖G q‖ ^ 2 ≤ C * U ^ 2 := by
    let F := 3 * ‖scale⁻¹ • e.symm (basis q.1)‖ *
      ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis q.2)‖
    let Q := (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2
    let H := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
    have hF : scale ^ 4 * F ^ 2 ≤ Q :=
      affineHighDerivative_frame_factor_le hscale hE e he hei q.1 q.2
    have hq : 0 ≤ Q := sq_nonneg _
    have hfac : 0 ≤ 360 * (2 * V + 1) := by positivity
    calc
      _ ≤ scale ^ 2 * (360 * 1 ^ 2 * scale ^ 2 * (2 * V + 1) * F ^ 2 * H) :=
        mul_le_mul_of_nonneg_left (hbound q.1 q.2) (sq_nonneg scale)
      _ = (360 * (2 * V + 1)) * (scale ^ 4 * F ^ 2) * H := by ring
      _ ≤ (360 * (2 * V + 1)) * Q * H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hfac) hgradNonneg
      _ ≤ (360 * (2 * V + 1)) * Q * (V * (D * U) ^ 2) :=
        mul_le_mul_of_nonneg_left hgradInt (mul_nonneg hfac hq)
      _ = C * U ^ 2 := by dsimp only [C, Q]; ring
  constructor
  · exact scaled_norm_finite_bundle_sq_le I G (zero_le_one.trans hscale) hC hU hpoint
  · intro m hm
    have hnot : m.1.1 ∉ S := fun h => (not_le_of_gt hm) (hS m.1.1 h)
    exact affineHighDerivativeKernel_bundle_repr_eq_zero_of_first_notMem scale e center Ψ S I hk m hnot

end NavierStokes

