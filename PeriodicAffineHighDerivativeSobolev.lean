import PeriodicAffineHighDerivativeEnergy
import AffineSobolevSpatialH1

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- The selected affine kernel is controlled by the Fourier–Sobolev
    coordinate of the compact chart test. -/
theorem exists_affineHighDerivativeKernel_sobolev_bound
    {scale σ : ℝ} (hscale : 1 ≤ scale) (hσ : 0 < σ) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Set Space) (hK : IsCompact K) (hKm : MeasurableSet K) (hΨK : tsupport Ψ ⊆ K)
    (S : Set WaveVector) (j i : Fin 3) {u z : AffinePacketVectorL2}
    (hrep : ∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ (chart x)))
    (hz : RepresentsFourierSobolev 1 u z) :
    let H := affineHighDerivativeKernel scale e center Ψ S j i
    let C := 3 * ‖scale⁻¹ • e.symm (basis j)‖ *
      ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)‖
    ∃ hkernel : Summable (periodicSourceKernelWeight H),
      ‖periodicSourceTest hσ H hkernel‖ ^ 2 ≤
        360 * σ ^ 2 * scale ^ 2 * (2 * (volume K).toReal + 1) * C ^ 2 *
          affineH1FourierConstant * ‖z‖ ^ 2 := by
  intro H C
  have hH1 := affineTestSpatialH1Energy_le_fourierSobolev (show (1 : ℝ) ≤ 1 by rfl) hΨ hc hrep hz
  have hΨnonneg : 0 ≤ ∫ y, ‖Ψ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hD : (∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) ≤ affineH1FourierConstant * ‖z‖ ^ 2 := by
    dsimp only [affineTestSpatialH1Energy] at hH1
    linarith
  obtain ⟨hkernel, henergy⟩ := exists_affineHighDerivativeKernel_spatialEnergy_bound
    hscale hσ e hdet center corner hΨ hc hcore K hK hKm hΨK S j i
  refine ⟨hkernel, ?_⟩
  have hcoeff : 0 ≤ 360 * σ ^ 2 * scale ^ 2 * (2 * (volume K).toReal + 1) * C ^ 2 := by
    have hv : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
    positivity
  calc
    _ ≤ (360 * σ ^ 2 * scale ^ 2 * (2 * (volume K).toReal + 1) * C ^ 2) *
        (∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) := henergy
    _ ≤ (360 * σ ^ 2 * scale ^ 2 * (2 * (volume K).toReal + 1) * C ^ 2) *
        (affineH1FourierConstant * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hD hcoeff
    _ = _ := by ring

end NavierStokes
