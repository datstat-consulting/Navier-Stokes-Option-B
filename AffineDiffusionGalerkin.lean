import AffineMovingDiffusionGenerator
import AffineAnnularMetricGalerkin

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- The time-dependent affine diffusion and frame stretch admit annular
    Galerkin adjoints with a common metric decay estimate. -/
theorem exists_affineDiffusion_metricGalerkin_adjoints
    {K : Set V} (hK : IsCompact K) {a b r E ν κ : ℝ}
    (hab : a ≤ b) (hκ : 0 < κ)
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) (Icc a b))
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    (hF' : ContinuousOn F' (Icc a b))
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν)
    (hframe : ∀ t ∈ Icc a b, ‖(A t).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : κ * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (padding : ℝ) (φ : Packet) (hφ : φ ∈ packetFourierBand K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet)
      (B D : ℝ → Packet →L[ℝ] Packet) (w : ℕ → ℝ → Packet),
      (∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂(volume : Measure V),
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ t u, (B t).adjoint u = D t u + affineFramePacketStretch (F t) (F' t) u) ∧
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧ (∀ n, Vn n ≤ packetFourierBand K) ∧
      (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧ ContinuousOn B (Icc a b) ∧
      (∀ n, w n b = Q n φ) ∧
      (∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
        ((hilbertPaddedGalerkinOperator (Q n) (B t) padding).adjoint (w n t)) (Icc a b) t) ∧
      (∀ n t, t ∈ Icc a b → w n t ∈ Vn n) ∧
      (∀ n t, t ∈ Icc a b → ‖affineFramePacketMetric (F t) (w n t)‖ ≤
        Real.exp (-κ * (b - t)) * (3 * ‖affineFramePacketMetric (F b) φ‖)) ∧
      ∀ n, (∫ t in a..b, ‖affineFramePacketMetric (F t) (w n t)‖ ^ 2) ≤
        9 * ‖affineFramePacketMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  obtain ⟨B, D, hsymbol, hformula, hB, hband, hgap⟩ := exists_affineBand_diffusionStretch_generator
    hK A hAinv F F' hFinv hF' hr hE hν hframe hbandRadius hbudget
  obtain ⟨Q, Vn, hfinite, hV, _hsmooth, hlim, hstage⟩ := exists_annular_metricGalerkin_adjoints hK
  obtain ⟨w, hwterm, hw, hwV, hwdecay, hwsquare⟩ :=
    hstage hab hκ B hB hband F F' hF hgap padding φ hφ
  exact ⟨Q, Vn, B, D, w, hsymbol, hformula, hfinite, hV, hlim, hB, hwterm, hw, hwV, hwdecay, hwsquare⟩

end NavierStokes
