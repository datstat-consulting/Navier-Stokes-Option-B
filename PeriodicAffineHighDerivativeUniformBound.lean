import PeriodicAffineHighDerivativeSobolev
import PeriodicAffineHighDerivativeFrameBound

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- After the physical-time scaling factor, the affine component bound
    is uniform over the stated compact frame class and all selectors. -/
theorem exists_affineHighDerivativeKernel_scaledSobolev_bound
    {scale σ E : ℝ} (hscale : 1 ≤ scale) (hσ : 0 < σ) (hE : 0 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Set Space) (hK : IsCompact K) (hKm : MeasurableSet K) (hΨK : tsupport Ψ ⊆ K)
    (S : Set WaveVector) (j i : Fin 3) {u z : AffinePacketVectorL2}
    (hrep : ∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ (chart x)))
    (hz : RepresentsFourierSobolev 1 u z) :
    let H := affineHighDerivativeKernel scale e center Ψ S j i
    ∃ hkernel : Summable (periodicSourceKernelWeight H),
      scale ^ 2 * ‖periodicSourceTest hσ H hkernel‖ ^ 2 ≤
        360 * σ ^ 2 * (2 * (volume K).toReal + 1) *
          (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 * affineH1FourierConstant * ‖z‖ ^ 2 := by
  intro H
  let C := 3 * ‖scale⁻¹ • e.symm (basis j)‖ *
    ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)‖
  have hframe : scale ^ 4 * C ^ 2 ≤ (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 :=
    affineHighDerivative_frame_factor_le hscale hE e he hei j i
  obtain ⟨hkernel, hbound⟩ := exists_affineHighDerivativeKernel_sobolev_bound
    hscale hσ e hdet center corner hΨ hc hcore K hK hKm hΨK S j i hrep hz
  have hvolume : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  have hfourier : 0 ≤ affineH1FourierConstant := by unfold affineH1FourierConstant; positivity
  have hfactor : 0 ≤ 360 * σ ^ 2 * (2 * (volume K).toReal + 1) * affineH1FourierConstant * ‖z‖ ^ 2 := by positivity
  refine ⟨hkernel, ?_⟩
  calc
    _ ≤ scale ^ 2 * (360 * σ ^ 2 * scale ^ 2 * (2 * (volume K).toReal + 1) * C ^ 2 *
          affineH1FourierConstant * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hbound (sq_nonneg scale)
    _ = (360 * σ ^ 2 * (2 * (volume K).toReal + 1) * affineH1FourierConstant * ‖z‖ ^ 2) *
          (scale ^ 4 * C ^ 2) := by ring
    _ ≤ (360 * σ ^ 2 * (2 * (volume K).toReal + 1) * affineH1FourierConstant * ‖z‖ ^ 2) *
          (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hframe hfactor
    _ = _ := by ring

end NavierStokes
