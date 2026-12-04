import AffineDualDiffusionGenerator
import AffineDualMetricContinuum

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- The annular diffusion and physical backward stretch have a
    Galerkin-to-continuum evolution with dual-metric decay. -/
theorem exists_affineBand_dualDiffusion_galerkin_continuum
    {K : Set V} (hK : IsCompact K) {a b r E ν κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) (Icc a b))
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    (hF' : ContinuousOn F' (Icc a b))
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν)
    (hframe : ∀ t ∈ Icc a b, ‖(A t).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : κ * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (padding : ℝ) (φ : Packet) (hφ : φ ∈ packetFourierBand K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet)
      (B D : ℝ → Packet →L[ℝ] Packet) (z : ℝ → Packet) (w : ℕ → ℝ → Packet),
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧ (∀ n, Vn n ≤ packetFourierBand K) ∧
      (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧
      (∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ t u, (B t).adjoint u = D t u - (affineFramePacketStretch (F t) (F' t)).adjoint u) ∧
      ContinuousOn B (Icc a b) ∧ z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((B t).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, z t ∈ packetFourierBand K) ∧
      (∀ n, w n b = Q n φ) ∧
      (∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
        ((hilbertPaddedGalerkinOperator (Q n) (B t) padding).adjoint (w n t)) (Icc a b) t) ∧
      (∀ n t, t ∈ Icc a b → w n t ∈ Vn n) ∧
      TendstoUniformlyOn w z atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) ∧
      (∫ t in a..b, ‖affineFramePacketDualMetric (F t) (z t)‖ ^ 2) ≤
        ‖affineFramePacketDualMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  obtain ⟨B, D, hsymbol, hformula, hB, hband, hgap⟩ :=
    exists_affineBand_dualDiffusionStretch_generator hK A hAinv F F' hFinv hF'
      hr hE hν hframe hbandRadius hbudget
  obtain ⟨Q, Vn, hfinite, hV, _hsmooth, hQconv, hcontinuum⟩ :=
    exists_annular_dualMetricGalerkin_continuum hK
  obtain ⟨z, w, hz, hevol, hzW, hwterm, hwevol, hwV, hwconv, hdecay, hsquare⟩ :=
    hcontinuum hab hκ B hB hband F F' hF hgap padding φ hφ
  exact ⟨Q, Vn, B, D, z, w, hfinite, hV, hQconv, hsymbol, hformula, hB, hz, hevol,
    hzW, hwterm, hwevol, hwV, hwconv, hdecay, hsquare⟩

end NavierStokes
