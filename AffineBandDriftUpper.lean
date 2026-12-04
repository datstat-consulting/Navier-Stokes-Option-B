import AffineBandGeneratorBounds
import AffineBandDriftMatrixBridge

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- All admissible Sobolev-coordinate choices give the same uniform
    drift bound on a compact band, independently of the affine frame. -/
theorem exists_uniform_affineBandDrift_upper {K : Set V} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ (Ccoord : Packet →L[ℝ] Packet),
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (Ccoord u)) →
      ∀ (F : Space ≃L[ℝ] Space) (ρ : Fin 3 → 𝓢(V, ℝ)) {M : ℝ},
      0 ≤ M → (∀ i x, |ρ i x| ≤ M) →
      ∀ u ∈ packetFourierBand K,
        ‖affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap
          (physicalBesselSchwartzDrift 1 le_rfl ρ (Ccoord (affineFramePacketMetric F u)))‖ ≤
            C * M * ‖u‖ := by
  obtain ⟨Cband, hCband, B, hB, hrep⟩ := exists_packetFourierBand_sobolevOperator hK 1
  let C := 9 * (2 * Real.pi) * Cband
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ccoord hcoord F ρ M hM hρ u hu
  have heq : Ccoord u = B u := (hcoord u hu).unique (hrep u hu)
  have hcoordBound : ‖Ccoord u‖ ≤ Cband * ‖u‖ := by
    rw [heq]
    exact B.le_of_opNorm_le hB u
  rw [affineMetricBandDrift_eq_physical Ccoord hcoord F ρ u hu]
  calc
    _ ≤ (9 * (2 * Real.pi) * M) * ‖Ccoord u‖ :=
      norm_physicalBesselSchwartzDrift_le_of_bound ρ hM hρ _
    _ ≤ (9 * (2 * Real.pi) * M) * (Cband * ‖u‖) :=
      mul_le_mul_of_nonneg_left hcoordBound (by positivity)
    _ = C * M * ‖u‖ := by dsimp only [C]; ring

end NavierStokes
