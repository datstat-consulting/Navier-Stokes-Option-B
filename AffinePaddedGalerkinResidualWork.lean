import AffineGalerkinResidualWork
import HilbertPaddedGalerkinTerminal

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 3000000 in
/-- For band-limited adjoints of padded Galerkin compressions, strong
    convergence of a residual's negative Sobolev coordinate gives the
    corresponding physical work-pairing limit. -/
theorem tendsto_paddedGalerkin_affineResidualWork
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (Q : ℕ → Packet →L[ℝ] Packet) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ v, Tendsto (fun n => Q n v) atTop (𝓝 v))
    (hQadj : ∀ n, (Q n).adjoint = Q n) (hQidem : ∀ n v, Q n (Q n v) = Q n v)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (hAcoercive : ∀ t ∈ Icc a b, ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t v⟫_ℝ)
    (z : ℝ → Packet) (w : ℕ → ℝ → Packet) (φ : Packet)
    (hzterm : z b = φ) (hwterm : ∀ n, w n b = Q n φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
      ((hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (w n t)) (Icc a b) t)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    {K : Set V} (hK : IsCompact K) (s : ℝ)
    (hwLp : ∀ n, MemLp (w n) 4 μ) (hzLp : MemLp z 4 μ)
    (hbandW : ∀ n, ∀ᵐ t ∂μ, w n t ∈ packetFourierBand K)
    (hbandZ : ∀ᵐ t ∂μ, z t ∈ packetFourierBand K)
    {r d : ℕ → ℝ → Packet} {r₀ d₀ : ℝ → Packet}
    (hd : ∀ n, MemLp (d n) (4 / 3) μ) (hd₀ : MemLp d₀ (4 / 3) μ)
    (hlimD : Tendsto (fun n => (eLpNorm (fun t => d n t - d₀ t) (4 / 3) μ).toReal)
      atTop (𝓝 0))
    (hr : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t))
    (hr₀ : ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r₀ t) (d₀ t)) :
    Tendsto (fun n => ∫ t, (⟪r n t, w n t⟫_ℂ).re ∂μ) atTop
      (𝓝 (∫ t, (⟪r₀ t, z t⟫_ℂ).re ∂μ)) := by
  have hlimW := tendstoUniformlyOn_paddedGalerkin_adjoints_projected_terminal
    hab hκ Q hM hQ hQadj hQidem A hA hAcoercive z w φ hzterm hwterm hz hw
  exact tendsto_affineGalerkin_residualWork_of_bandAdjoint_limit
    hμ hK s hwLp hzLp hbandW hbandZ hlimW hd hd₀ hlimD hr hr₀

end NavierStokes
