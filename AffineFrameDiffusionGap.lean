import AffineFourierDiffusionGap
import AffineFrameAdjointDecay

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- The scalar affine diffusion gap survives the paper's inverse-transpose
    metric factor, which commutes with the Fourier diffusion multiplier. -/
theorem affineFrame_metric_diffusion_gap
    {K : Set V} {r E ν κ : ℝ} (A : V ≃L[ℝ] V)
    (hr : 0 ≤ r) (hE : 0 < E) (hframe : ‖A.toContinuousLinearMap‖ ≤ E) (hν : 0 ≤ ν)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : κ * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (e : Space ≃L[ℝ] Space) (u d : Packet) (hu : u ∈ packetFourierBand K)
    (hd : ∀ᵐ ξ ∂(volume : Measure V), (𝓕 d : Packet) ξ =
      ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) :
    κ * ‖affineFramePacketMetric e u‖ ^ 2 ≤
      ⟪affineFramePacketMetric e u, affineFramePacketMetric e d⟫_ℝ := by
  let D := (affineFrameInverseTranspose e).toContinuousLinearMap
  have huD : D.compLpL 2 (volume : Measure V) u ∈ packetFourierBand K :=
    packetFourierBand_compLpL K D hu
  have hdD : ∀ᵐ ξ ∂(volume : Measure V), (𝓕 (D.compLpL 2 volume d) : Packet) ξ =
      ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) •
        (𝓕 (D.compLpL 2 volume u) : Packet) ξ := by
    rw [fourier_compLpL, fourier_compLpL]
    filter_upwards [hd, D.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) (𝓕 d),
      D.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) (𝓕 u)] with ξ hξ hdξ huξ
    rw [hdξ, huξ, hξ, map_smul]
  change κ * ‖D.compLpL 2 volume u‖ ^ 2 ≤
    ⟪D.compLpL 2 volume u, D.compLpL 2 volume d⟫_ℝ
  exact affineMetricDiffusion_fourier_pairing_gap A hr hE hframe hν hbandRadius hbudget _ _ huD hdD

end NavierStokes
