import AffineAnnularGalerkinSections
import AffinePaddedGalerkinResidualWork

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 3000000 in
/-- One family of finite annular sections supplies the projected-adjoint
    and residual-work limit at every admissible fixed stage. -/
theorem exists_annularGalerkin_residualWork_family {K : Set V} (hK : IsCompact K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet),
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧
      (∀ n, Vn n ≤ packetFourierBand K) ∧
      (∀ n x, x ∈ Vn n → ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (x : V → C³)) ∧
      (∀ n x, x ∈ packetFourierBand K → Q n x ∈ Vn n) ∧
      ∀ {a b κ : ℝ}, a ≤ b → 0 < κ →
      ∀ (A : ℝ → Packet →L[ℝ] Packet), ContinuousOn A (Icc a b) →
      (∀ t ∈ Icc a b, ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t v⟫_ℝ) →
      ∀ (z : ℝ → Packet) (w : ℕ → ℝ → Packet) (φ : Packet),
      z b = φ → (∀ n, w n b = Q n φ) →
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) →
      (∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
        ((hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (w n t)) (Icc a b) t) →
      ∀ {μ : Measure ℝ}, IsFiniteMeasure μ → (∀ᵐ t ∂μ, t ∈ Icc a b) → ∀ s : ℝ,
      (∀ n, MemLp (w n) 4 μ) → MemLp z 4 μ →
      (∀ n, ∀ᵐ t ∂μ, w n t ∈ packetFourierBand K) →
      (∀ᵐ t ∂μ, z t ∈ packetFourierBand K) →
      ∀ (r d : ℕ → ℝ → Packet) (r₀ d₀ : ℝ → Packet),
      (∀ n, MemLp (d n) (4 / 3) μ) → MemLp d₀ (4 / 3) μ →
      Tendsto (fun n => (eLpNorm (fun t => d n t - d₀ t) (4 / 3) μ).toReal) atTop (𝓝 0) →
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t)) →
      (∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r₀ t) (d₀ t)) →
      Tendsto (fun n => ∫ t, (⟪r n t, w n t⟫_ℂ).re ∂μ) atTop
        (𝓝 (∫ t, (⟪r₀ t, z t⟫_ℂ).re ∂μ)) := by
  obtain ⟨Q, Vn, hfinite, hV, hnorm, hQ, hQadj, hQidem, hband⟩ :=
    exists_annularGalerkinSections hK.isClosed.measurableSet
  refine ⟨Q, Vn, hfinite, hV, ?_, hband, ?_⟩
  · intro n x hx
    exact packetFourierBand_compact_exists_smoothRepresentative hK (hV n hx)
  intro a b κ hab hκ A hA hAcoercive z w φ hzterm hwterm hz hw μ hμfinite hμ s
    hwLp hzLp hbandW hbandZ r d r₀ d₀ hd hd₀ hlimD hr hr₀
  letI : IsFiniteMeasure μ := hμfinite
  have hM : ∀ n, ‖Q n‖ ≤ ((3 : ℝ≥0) : ℝ) := by simpa using hnorm
  exact tendsto_paddedGalerkin_affineResidualWork hab hκ Q hM hQ hQadj hQidem
    A hA hAcoercive z w φ hzterm hwterm hz hw hμ hK s hwLp hzLp hbandW hbandZ
    hd hd₀ hlimD hr hr₀

end NavierStokes
