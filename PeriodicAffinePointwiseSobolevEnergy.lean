import PeriodicAffineEnergySobolevBridge
import AffineSobolevSpatialH1
import PeriodicDynamicAffineAutomaticSource

open Filter MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A pointwise bound on Fourier–Sobolev coordinates gives the uniform
    spatial test-energy bound needed for a root-wavelength payment. -/
theorem MovingAffineTestGeometry.pointwiseEnergy_of_fourierSobolev
    {duration E R L s B : ℝ} {e : ℝ → Space ≃L[ℝ] Space} {Ψ : ℝ → Space → Space}
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hs : 1 ≤ s) (hB : 0 ≤ B)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hrep : ∀ t ∈ Icc 0 duration, ∃ u z : AffinePacketVectorL2,
      (∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ t (chart x))) ∧
      RepresentsFourierSobolev s u z ∧ ‖z‖ ≤ B) :
    ∀ t ∈ Icc 0 duration,
      affineResidualTestEnergy E R (Ψ t) ≤
        (Real.sqrt (affineResidualSpatialEnergyConstant E R * affineH1FourierConstant) * B) ^ 2 := by
  have hC : 0 ≤ affineResidualSpatialEnergyConstant E R := by
    unfold affineResidualSpatialEnergyConstant
    positivity
  have hF : 0 ≤ affineH1FourierConstant := by unfold affineH1FourierConstant; positivity
  intro t ht
  obtain ⟨K, hK, hsmooth, hsupp, _, _⟩ := geom.support
  have hcompact : HasCompactSupport (Ψ t) := hK.of_isClosed_subset (isClosed_tsupport _) (hsupp t ht)
  obtain ⟨u, z, hu, hz, hnorm⟩ := hrep t ht
  have hH := affineTestSpatialH1Energy_le_fourierSobolev hs (hsmooth t ht) hcompact hu hz
  have hbase := affineResidualTestEnergy_le_spatialH1 hE hR (e t) (hframe t ht) (hsmooth t ht) (geom.core t ht)
  have hbound : affineTestSpatialH1Energy (Ψ t) ≤ affineH1FourierConstant * B ^ 2 :=
    hH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hF)
  have hprod := mul_le_mul_of_nonneg_left hbound hC
  have heq : (Real.sqrt (affineResidualSpatialEnergyConstant E R * affineH1FourierConstant) * B) ^ 2 =
      affineResidualSpatialEnergyConstant E R * (affineH1FourierConstant * B ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC hF)]
    ring
  rw [heq]
  dsimp only [affineTestSpatialH1Energy] at hbound hprod
  exact hbase.trans hprod

end NavierStokes
