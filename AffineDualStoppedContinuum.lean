import AffineDualStoppedGenerator
import AffineDualMetricContinuum

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 9000000 in
/-- The stopped dual generator, including compressed transport and the
    remainder, is obtained as the limit of annular Galerkin adjoints. -/
theorem exists_affineBand_dualStopped_galerkin_continuum
    {K : Set V} (hK : IsCompact K) {a b r E ν κ loss M Ddiv : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) (Icc a b))
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hFderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    (hF' : ContinuousOn F' (Icc a b))
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : ContinuousOn ρ (Icc a b))
    (hM : 0 ≤ M) (hDdiv : 0 ≤ Ddiv)
    (hbound : ∀ t ∈ Icc a b, ∀ i x, |ρ t i x| ≤ M)
    (hdiv : ∀ t ∈ Icc a b, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ Ddiv)
    (R : ℝ → Packet →L[ℝ] Packet) (hR : ContinuousOn R (Icc a b))
    (hRwork : ∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K,
      -(loss * ‖affineFramePacketDualMetric (F t) u‖ ^ 2) ≤
        ⟪affineFramePacketDualMetric (F t) u, affineFramePacketDualMetric (F t) (R t u)⟫_ℝ)
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν)
    (hframe : ∀ t ∈ Icc a b, ‖(A t).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : (κ + loss + Ddiv / 2) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (padding : ℝ) (φ : Packet) (hφ : φ ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet)
      (B D : ℝ → Packet →L[ℝ] Packet) (C : Packet →L[ℝ] Packet)
      (z : ℝ → Packet) (w : ℕ → ℝ → Packet),
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u)) ∧
      (∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ t u, (B t).adjoint u = D t u - (affineFramePacketStretch (F t) (F' t)).adjoint u +
        (affineCompactBandDrift hK C (ρ t)).adjoint u + P (R t (P u))) ∧
      (∀ t ∈ Icc a b, ∀ u,
        (affineCompactBandDrift hK C (ρ t)).adjoint u =
          -P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (C (P u))) -
            P (schwartzRealL2Multiplier (schwartzDriftDivergence (ρ t)) (P u))) ∧
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧ (∀ n, Vn n ≤ packetFourierBand K) ∧
      (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧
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
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨B, D, C, hC, hsymbol, hformula, hB, hband, hgap⟩ :=
    exists_affineBand_dualStopped_generator hK A hAinv F F' hFinv hF' ρ hρ hM hDdiv
      hbound hdiv R hR hRwork hr hE hν hframe hbandRadius hbudget
  obtain ⟨Q, Vn, hfinite, hV, _hsmooth, hQconv, hcontinuum⟩ :=
    exists_annular_dualMetricGalerkin_continuum hK
  obtain ⟨z, w, hz, hevol, hzW, hwterm, hwevol, hwV, hwconv, hdecay, hsquare⟩ :=
    hcontinuum hab hκ B hB hband F F' hFderiv hgap padding φ hφ
  refine ⟨Q, Vn, B, D, C, z, w, hC, hsymbol, hformula, ?_, hfinite, hV, hQconv,
    hB, hz, hevol, hzW, hwterm, hwevol, hwV, hwconv, hdecay, hsquare⟩
  intro t ht u
  exact affineCompactBandDrift_adjoint_apply hK C hC (ρ t) hM hDdiv (hbound t ht) (hdiv t ht) u

end NavierStokes
