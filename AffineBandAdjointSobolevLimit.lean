import UniformTrajectoryLpConvergence
import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

/-- Uniform convergence of band-limited adjoints gives strong time-Lp
    convergence of one fixed Sobolev-coordinate representation. -/
theorem exists_bandAdjoint_sobolev_coordinate_limit
    {X : Type*} [MeasurableSpace X] [UniformSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} (hS : ∀ᵐ t ∂μ, t ∈ S)
    {K : Set V} (hK : IsCompact K) (s : ℝ) (p : ℝ≥0∞)
    {w : ℕ → X → Packet} {z : X → Packet}
    (hbandW : ∀ n, ∀ᵐ t ∂μ, w n t ∈ packetFourierBand K)
    (hbandZ : ∀ᵐ t ∂μ, z t ∈ packetFourierBand K)
    (hmeas : ∀ n, AEStronglyMeasurable (fun t => w n t - z t) μ)
    (hlim : TendstoUniformlyOn w z atTop S) :
    ∃ C ≥ (0 : ℝ), ∃ B : Packet →L[ℝ] Packet, ‖B‖ ≤ C ∧
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s (w n t) (B (w n t))) ∧
      (∀ᵐ t ∂μ, RepresentsFourierSobolev s (z t) (B (z t))) ∧
      Tendsto (fun n => (eLpNorm (fun t => B (w n t) - B (z t)) p μ).toReal)
        atTop (𝓝 0) := by
  obtain ⟨C, hC, B, hB, hrep⟩ := exists_packetFourierBand_sobolevOperator hK s
  refine ⟨C, hC, B, hB, ?_, ?_, ?_⟩
  · intro n
    filter_upwards [hbandW n] with t ht
    exact hrep _ ht
  · filter_upwards [hbandZ] with t ht
    exact hrep _ ht
  · apply tendsto_eLpNorm_clm_sub_of_uniformOn_support hS B _ hlim
    intro n
    simpa only [map_sub] using B.continuous.comp_aestronglyMeasurable (hmeas n)

end NavierStokes
