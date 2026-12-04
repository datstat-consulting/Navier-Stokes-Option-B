import AffineHeatPacketSobolev

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 10000000 in
/-- Compact-band heat packets with a fixed spatial cutoff have a common
    affine test-energy bound, independent of the heat times and packet count. -/
theorem exists_uniform_heatLocalizedBand_affineTestEnergy
    {K : Set V} (hK : IsCompact K) (χ : 𝓢(V, ℂ))
    {duration E R L s B : ℝ} (hE : 1 ≤ E) (hR : 0 ≤ R) (hs : 1 ≤ s) (hB : 0 ≤ B) :
    ∃ N ≥ (0 : ℝ), ∀ cutoffRadius (hcutoff : 1 ≤ cutoffRadius),
      ∀ (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
      MovingAffineTestGeometry duration R L e Ψ →
      (∀ t ∈ Icc 0 duration, ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      (∀ t ∈ Icc 0 duration, ∃ h : ℝ, ∃ u : Packet,
        ‖u‖ ≤ B ∧ (∀ᵐ ξ ∂volume, ξ ∉ K → (𝓕 u) ξ = 0) ∧
        (∀ᵐ x ∂volume,
          (schwartzCutoffL2 (dilatedSpatialCutoff χ cutoffRadius (zero_lt_one.trans_le hcutoff).ne')
            (heatVelocity h u)) x = complexAffineVelocity (Ψ t (chart x)))) →
      ∀ t ∈ Icc 0 duration, affineResidualTestEnergy E R (Ψ t) ≤ N ^ 2 := by
  obtain ⟨C, hC, hlocalized⟩ := exists_heatLocalizedBand_fourierSobolev_bound hK χ (show 0 ≤ s by linarith)
  let N := Real.sqrt (affineResidualSpatialEnergyConstant E R * affineH1FourierConstant) * (C * B)
  have hN : 0 ≤ N := by dsimp only [N]; exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC hB)
  refine ⟨N, hN, ?_⟩
  intro cutoffRadius hcutoff e Ψ geom hframe hfamily
  obtain ⟨Z, hZ, hZrep⟩ := hlocalized cutoffRadius hcutoff
  have hrep : ∀ t ∈ Icc 0 duration, ∃ v z : AffinePacketVectorL2,
      (∀ᵐ x ∂volume, v x = complexAffineVelocity (Ψ t (chart x))) ∧
      RepresentsFourierSobolev s v z ∧ ‖z‖ ≤ C * B := by
    intro t ht
    obtain ⟨h, u, hu, hband, hvalue⟩ := hfamily t ht
    obtain ⟨hcoord, hnorm⟩ := hZrep h u hband
    refine ⟨_, Z (heatVelocity h u), hvalue, hcoord, ?_⟩
    exact hnorm.trans (mul_le_mul_of_nonneg_left hu hC)
  simpa only [N] using geom.pointwiseEnergy_of_fourierSobolev hE hR hs (mul_nonneg hC hB) hframe hrep

end NavierStokes
