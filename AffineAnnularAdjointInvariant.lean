import HilbertPaddedGalerkinInvariant
import AffinePaddedGalerkinResidualWork
import AffineBandlimitedHilbert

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
/-- The full and projected backward adjoints stay in the Fourier band
    when the uncompressed adjoint generator preserves that band. -/
theorem affine_padded_adjoints_mem_fourierBand
    {K : Set V} (hK : MeasurableSet K) {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (Q : ℕ → Packet →L[ℝ] Packet)
    (hQadj : ∀ n, (Q n).adjoint = Q n) (hQidem : ∀ n v, Q n (Q n v) = Q n v)
    (hQband : ∀ n v, v ∈ packetFourierBand K → Q n v ∈ packetFourierBand K)
    (A : ℝ → Packet →L[ℝ] Packet)
    (hAcoercive : ∀ t ∈ Icc a b, ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t v⟫_ℝ)
    (hAband : ∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, (A t).adjoint v ∈ packetFourierBand K)
    (z : ℝ → Packet) (w : ℕ → ℝ → Packet) (φ : Packet)
    (hφ : φ ∈ packetFourierBand K) (hzterm : z b = φ) (hwterm : ∀ n, w n b = Q n φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
      ((hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (w n t)) (Icc a b) t) :
    (∀ t ∈ Icc a b, z t ∈ packetFourierBand K) ∧
      ∀ n t, t ∈ Icc a b → w n t ∈ packetFourierBand K := by
  let W := packetFourierBand K
  letI : CompleteSpace W := (isClosed_packetFourierBand hK).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  exact hilbert_padded_adjoints_mem_invariant_subspace hab hκ W Q hQadj hQidem hQband
    A hAcoercive hAband z w φ hφ hzterm hwterm hz hw

set_option maxHeartbeats 3000000 in
/-- The residual-work limit follows from band preservation of the
    operator; no separate band hypotheses on the adjoint trajectories
    are needed. -/
theorem tendsto_paddedGalerkin_affineResidualWork_of_band_generator
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (Q : ℕ → Packet →L[ℝ] Packet) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ v, Tendsto (fun n => Q n v) atTop (𝓝 v))
    (hQadj : ∀ n, (Q n).adjoint = Q n) (hQidem : ∀ n v, Q n (Q n v) = Q n v)
    {K : Set V} (hK : IsCompact K)
    (hQband : ∀ n v, v ∈ packetFourierBand K → Q n v ∈ packetFourierBand K)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (hAcoercive : ∀ t ∈ Icc a b, ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t v⟫_ℝ)
    (hAband : ∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, (A t).adjoint v ∈ packetFourierBand K)
    (z : ℝ → Packet) (w : ℕ → ℝ → Packet) (φ : Packet)
    (hφ : φ ∈ packetFourierBand K) (hzterm : z b = φ) (hwterm : ∀ n, w n b = Q n φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
      ((hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (w n t)) (Icc a b) t)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b) (s : ℝ)
    (hwLp : ∀ n, MemLp (w n) 4 μ) (hzLp : MemLp z 4 μ)
    {r d : ℕ → ℝ → Packet} {r₀ d₀ : ℝ → Packet}
    (hd : ∀ n, MemLp (d n) (4 / 3) μ) (hd₀ : MemLp d₀ (4 / 3) μ)
    (hlimD : Tendsto (fun n => (eLpNorm (fun t => d n t - d₀ t) (4 / 3) μ).toReal)
      atTop (𝓝 0))
    (hr : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t))
    (hr₀ : ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r₀ t) (d₀ t)) :
    Tendsto (fun n => ∫ t, (⟪r n t, w n t⟫_ℂ).re ∂μ) atTop
      (𝓝 (∫ t, (⟪r₀ t, z t⟫_ℂ).re ∂μ)) := by
  obtain ⟨hzband, hwband⟩ := affine_padded_adjoints_mem_fourierBand hK.isClosed.measurableSet
    hab hκ.le Q hQadj hQidem hQband A hAcoercive hAband z w φ hφ hzterm hwterm hz hw
  have hbandW (n : ℕ) : ∀ᵐ t ∂μ, w n t ∈ packetFourierBand K :=
    hμ.mono (fun t ht => hwband n t ht)
  have hbandZ : ∀ᵐ t ∂μ, z t ∈ packetFourierBand K :=
    hμ.mono (fun t ht => hzband t ht)
  exact tendsto_paddedGalerkin_affineResidualWork hab hκ Q hM hQ hQadj hQidem
    A hA hAcoercive z w φ hzterm hwterm hz hw hμ hK s hwLp hzLp hbandW hbandZ
    hd hd₀ hlimD hr hr₀

end NavierStokes
