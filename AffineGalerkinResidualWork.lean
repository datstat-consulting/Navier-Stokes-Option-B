import AffineBandAdjointSobolevLimit
import AffineMildAutomaticBounds

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

set_option maxHeartbeats 2500000 in
/-- Strong convergence of a negative Sobolev residual coordinate and
    uniform convergence of band-limited adjoints imply convergence of the
    physical residual work on the time measure. -/
theorem tendsto_affineGalerkin_residualWork_of_bandAdjoint_limit
    {X : Type*} [MeasurableSpace X] [UniformSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} (hS : ∀ᵐ t ∂μ, t ∈ S)
    {K : Set V} (hK : IsCompact K) (s : ℝ)
    {w r d : ℕ → X → Packet} {z r₀ d₀ : X → Packet}
    (hw : ∀ n, MemLp (w n) 4 μ) (hz : MemLp z 4 μ)
    (hbandW : ∀ n, ∀ᵐ t ∂μ, w n t ∈ packetFourierBand K)
    (hbandZ : ∀ᵐ t ∂μ, z t ∈ packetFourierBand K)
    (hlimW : TendstoUniformlyOn w z atTop S)
    (hd : ∀ n, MemLp (d n) (4 / 3) μ) (hd₀ : MemLp d₀ (4 / 3) μ)
    (hlimD : Tendsto (fun n => (eLpNorm (fun t => d n t - d₀ t) (4 / 3) μ).toReal)
      atTop (𝓝 0))
    (hr : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t))
    (hr₀ : ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r₀ t) (d₀ t)) :
    Tendsto (fun n => ∫ t, (⟪r n t, w n t⟫_ℂ).re ∂μ) atTop
      (𝓝 (∫ t, (⟪r₀ t, z t⟫_ℂ).re ∂μ)) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun t => w n t - z t) μ := by
    simpa only [Pi.sub_apply] using ((hw n).sub hz).aestronglyMeasurable
  obtain ⟨C, hC, B, hB, hrepW, hrepZ, hlimZ⟩ :=
    exists_bandAdjoint_sobolev_coordinate_limit hS hK s 4 hbandW hbandZ hmeas hlimW
  have hBW (n : ℕ) : MemLp (fun t => B (w n t)) 4 μ :=
    (hw n).continuousLinearMap_comp B
  have hBZ : MemLp (fun t => B (z t)) 4 μ := hz.continuousLinearMap_comp B
  exact @tendsto_integral_physicalResidualPairing_of_strong_coordinates_auto
    C³ X _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) _ μ s
    r w d (fun n t => B (w n t)) r₀ z d₀ (fun t => B (z t))
    hd hd₀ hBW hBZ hlimD hlimZ hr hrepW hr₀ hrepZ

end NavierStokes
