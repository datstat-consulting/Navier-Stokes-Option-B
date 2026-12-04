import AffineHeatStress
import AffineAnnularEnergyTest
import PeriodicAffinePointwiseSobolevEnergy

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance heatPacketScalarTower : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

/-- Heat evolution preserves an arbitrary prescribed Fourier support. -/
theorem heatVelocity_fourier_support {K : Set V} (h : ℝ) (u : Packet)
    (hu : ∀ᵐ ξ ∂volume, ξ ∉ K → (𝓕 u) ξ = 0) :
    ∀ᵐ ξ ∂volume, ξ ∉ K → (𝓕 (heatVelocity h u)) ξ = 0 := by
  have hfourier : (𝓕 (heatVelocity h u) : Packet) = heatFourierMultiplier h (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  rw [hfourier]
  filter_upwards [coeFn_heatFourierMultiplier h (𝓕 u), hu] with ξ hmul hzero hξ
  rw [hmul, hzero hξ]
  exact smul_zero _

/-- A fixed compact Fourier band and a spatial Schwartz cutoff give a
    uniform Sobolev bound for all heat times and all cutoff radii at least one. -/
theorem exists_heatLocalizedBand_fourierSobolev_bound
    {K : Set V} (hK : IsCompact K) (χ : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ R (hR : 1 ≤ R), ∃ B : Packet →L[ℝ] Packet, ‖B‖ ≤ C ∧
      ∀ (h : ℝ) (u : Packet), (∀ᵐ ξ ∂volume, ξ ∉ K → (𝓕 u) ξ = 0) →
        RepresentsFourierSobolev s
          (schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') (heatVelocity h u))
          (B (heatVelocity h u)) ∧ ‖B (heatVelocity h u)‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hlocalized⟩ := @exists_spatiallyLocalizedBand_fourierSobolevOperator
    C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) K hK χ s hs
  refine ⟨C, hC, ?_⟩
  intro R hR
  obtain ⟨B, hB, hrep⟩ := hlocalized R hR
  refine ⟨B, hB, ?_⟩
  intro h u hu
  refine ⟨hrep (heatVelocity h u) (heatVelocity_fourier_support h u hu), ?_⟩
  calc
    ‖B (heatVelocity h u)‖ ≤ C * ‖heatVelocity h u‖ := B.le_of_opNorm_le hB _
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_left (norm_heatVelocity_le h u) hC

end NavierStokes
