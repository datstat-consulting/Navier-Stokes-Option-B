import PeriodicAffineHighKernelBundleBound
import PeriodicAffineHighKernelSupport

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- Every component in a finite bundle vanishes outside the selected
    first-input frequencies. -/
theorem affineHighDerivativeKernel_bundle_repr_eq_zero_of_first_notMem
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space)
    (S : Set WaveVector) (I : Finset (Fin 3 × Fin 3))
    (hk : ∀ j i, Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center Ψ S j i)))
    (m : PeriodicSourceIndex) (hm : m.1.1 ∉ S) :
    physicalPeriodicSourceBasis.repr
      (∑ q ∈ I, periodicSourceTest zero_lt_one (affineHighDerivativeKernel scale e center Ψ S q.1 q.2)
        (hk q.1 q.2)) m = 0 := by
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro q hq
  exact affineHighDerivativeKernel_source_repr_eq_zero_of_first_notMem scale e center Ψ S q.1 q.2
    (hk q.1 q.2) m hm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- One finite affine high-input bundle has a scale-uniform source norm
    and retains the high-first-input support of its components. -/
theorem exists_affineSelectedHighKernelBundle_uniform_bound_and_support
    {scale E lower : ℝ} (hscale : 1 ≤ scale) (hE : 0 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Set Space) (hK : IsCompact K) (hKm : MeasurableSet K) (hΨK : tsupport Ψ ⊆ K)
    (S : Set WaveVector) (hS : ∀ n ∈ S, lower ≤ frequencyMagnitude n)
    (I : Finset (Fin 3 × Fin 3)) {u z : AffinePacketVectorL2}
    (hrep : ∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ (chart x)))
    (hz : RepresentsFourierSobolev 1 u z) :
    let D := 360 * (2 * (volume K).toReal + 1) *
      (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 * affineH1FourierConstant
    ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center Ψ S j i)),
      let G : PhysicalPeriodicSource := ∑ q ∈ I, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel scale e center Ψ S q.1 q.2) (hk q.1 q.2)
      scale ^ 2 * ‖G‖ ^ 2 ≤ (I.card : ℝ) ^ 2 * D * ‖z‖ ^ 2 ∧
      ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower → physicalPeriodicSourceBasis.repr G m = 0 := by
  classical
  intro D
  have hsingle (j i : Fin 3) := exists_affineHighDerivativeKernel_scaledSobolev_bound
    hscale zero_lt_one hE e he hei hdet center corner hΨ hc hcore K hK hKm hΨK S j i hrep hz
  choose hk hbound using hsingle
  refine ⟨hk, ?_⟩
  let G (q : Fin 3 × Fin 3) : PhysicalPeriodicSource := periodicSourceTest zero_lt_one
    (affineHighDerivativeKernel scale e center Ψ S q.1 q.2) (hk q.1 q.2)
  have hD : 0 ≤ D := by
    have hv : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
    have hf : 0 ≤ affineH1FourierConstant := by unfold affineH1FourierConstant; positivity
    dsimp only [D]
    positivity
  have hpoint (q : Fin 3 × Fin 3) (_hq : q ∈ I) : scale ^ 2 * ‖G q‖ ^ 2 ≤ D * ‖z‖ ^ 2 := by
    simpa only [G, D, one_pow, mul_one, mul_assoc] using hbound q.1 q.2
  constructor
  · exact scaled_norm_finite_bundle_sq_le I G (zero_le_one.trans hscale) hD (norm_nonneg z) hpoint
  · intro m hm
    have hnot : m.1.1 ∉ S := fun h => (not_le_of_gt hm) (hS m.1.1 h)
    exact affineHighDerivativeKernel_bundle_repr_eq_zero_of_first_notMem scale e center Ψ S I hk m hnot

end NavierStokes
