import AffineHeatPacketSobolev

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

/-- Applying a compactly supported annular Fourier multiplier before
    heat evolution supplies the band and a uniform Sobolev bound for
    every spatially cut-off heat detector. -/
theorem exists_annularHeatDetector_fourierSobolev_bound
    {K : Set V} (hK : IsCompact K) (p χ : 𝓢(V, ℂ))
    (hp : ∀ ξ ∉ K, p ξ = 0) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ R (hR : 1 ≤ R), ∃ B : Packet →L[ℝ] Packet,
      ∀ (h : ℝ) (u : Packet),
        RepresentsFourierSobolev s
          (schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne')
            (heatVelocity h (affineAnnularVelocity p u)))
          (B (heatVelocity h (affineAnnularVelocity p u))) ∧
        ‖B (heatVelocity h (affineAnnularVelocity p u))‖ ≤ C * ‖u‖ := by
  obtain ⟨C₀, hC₀, hlocalized⟩ := exists_heatLocalizedBand_fourierSobolev_bound hK χ hs
  let C := C₀ * SchwartzMap.seminorm ℂ 0 0 p
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R hR
  obtain ⟨B, hB, hrep⟩ := hlocalized R hR
  refine ⟨B, ?_⟩
  intro h u
  obtain ⟨hz, hnorm⟩ := hrep h (affineAnnularVelocity p u) (ae_fourier_affineAnnularVelocity_zero_off p hp u)
  refine ⟨hz, ?_⟩
  calc
    _ ≤ C₀ * ‖affineAnnularVelocity p u‖ := hnorm
    _ ≤ C₀ * (SchwartzMap.seminorm ℂ 0 0 p * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_affineAnnularVelocity_le p u) hC₀
    _ = C * ‖u‖ := by dsimp only [C]; ring

end NavierStokes
