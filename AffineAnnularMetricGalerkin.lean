import AffineMetricCompatibleGalerkin
import AffineBandAdjointDecay

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- One metric-compatible annular Galerkin family supplies finite-section
    adjoints with uniform metric decay and square bounds. -/
theorem exists_annular_metricGalerkin_adjoints {K : Set V} (hK : IsCompact K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet),
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧ (∀ n, Vn n ≤ packetFourierBand K) ∧
      (∀ n x, x ∈ Vn n → ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (x : V → C³)) ∧
      (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧
      ∀ {a b κ : ℝ}, a ≤ b → 0 < κ →
      ∀ (A : ℝ → Packet →L[ℝ] Packet), ContinuousOn A (Icc a b) →
      (∀ t ∈ Icc a b, ∀ x ∈ packetFourierBand K, (A t).adjoint x ∈ packetFourierBand K) →
      ∀ (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space),
      (∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t) →
      (∀ t ∈ Icc a b, ∀ x ∈ packetFourierBand K,
        κ * ‖affineFramePacketMetric (F t) x‖ ^ 2 ≤
          ⟪affineFramePacketMetric (F t) x,
            affineFramePacketMetric (F t) ((A t).adjoint x - affineFramePacketStretch (F t) (F' t) x)⟫_ℝ) →
      ∀ (padding : ℝ) (φ : Packet), φ ∈ packetFourierBand K →
      ∃ w : ℕ → ℝ → Packet,
        (∀ n, w n b = Q n φ) ∧
        (∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
          ((hilbertPaddedGalerkinOperator (Q n) (A t) padding).adjoint (w n t)) (Icc a b) t) ∧
        (∀ n t, t ∈ Icc a b → w n t ∈ Vn n) ∧
        (∀ n t, t ∈ Icc a b → ‖affineFramePacketMetric (F t) (w n t)‖ ≤
          Real.exp (-κ * (b - t)) * (3 * ‖affineFramePacketMetric (F b) φ‖)) ∧
        ∀ n, (∫ t in a..b, ‖affineFramePacketMetric (F t) (w n t)‖ ^ 2) ≤
          9 * ‖affineFramePacketMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  obtain ⟨Q, Vn, hfinite, hV, hsmooth, hnorm, hlim, hQadj, hQidem, hmem, hcomm⟩ :=
    exists_metricCompatible_annularGalerkinSections hK
  refine ⟨Q, Vn, hfinite, hV, hsmooth, hlim, ?_⟩
  intro a b κ hab hκ A hA hAW F F' hF hgap padding φ hφ
  let W := packetFourierBand K
  letI : CompleteSpace W := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  have hQW (n : ℕ) (x : Packet) (hx : x ∈ W) : Q n x ∈ W := hV n (hmem n x hx)
  have hwexists (n : ℕ) : ∃ z : ℝ → Packet, z b = Q n φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator (Q n) (A t) padding).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, z t ∈ W) ∧ (∀ t ∈ Icc a b, Q n (z t) = z t) ∧
      (∀ t ∈ Icc a b, ‖affineFramePacketMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) (Q n φ)‖) ∧
      (∫ t in a..b, ‖affineFramePacketMetric (F t) (z t)‖ ^ 2) ≤
        ‖affineFramePacketMetric (F b) (Q n φ)‖ ^ 2 / (2 * κ) := by
    apply exists_affineFrame_band_adjoint_decay hab hκ W (Q n) (hQadj n) (hQidem n)
      (hQW n) (hcomm n) A hA padding hAW F F' hF ?_ (Q n φ) (hQW n φ hφ) (hQidem n φ)
    intro t ht x hx _
    exact hgap t ht x hx
  choose w hwterm hw hwW hwQ hwdecay hwsquare using hwexists
  have hterminal (n : ℕ) : ‖affineFramePacketMetric (F b) (Q n φ)‖ ≤
      3 * ‖affineFramePacketMetric (F b) φ‖ := by
    have hcomm' : Q n (affineFramePacketMetric (F b) φ) =
        affineFramePacketMetric (F b) (Q n φ) :=
      hcomm n (affineFrameInverseTranspose (F b)).toContinuousLinearMap φ
    rw [← hcomm']
    exact ((Q n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg _))
  refine ⟨w, hwterm, hw, ?_, ?_, ?_⟩
  · intro n t ht
    exact (hwQ n t ht) ▸ hmem n (w n t) (hwW n t ht)
  · intro n t ht
    exact (hwdecay n t ht).trans (mul_le_mul_of_nonneg_left (hterminal n) (Real.exp_nonneg _))
  · intro n
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hterminal n) 2
    calc
      _ ≤ ‖affineFramePacketMetric (F b) (Q n φ)‖ ^ 2 / (2 * κ) := hwsquare n
      _ ≤ (3 * ‖affineFramePacketMetric (F b) φ‖) ^ 2 / (2 * κ) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      _ = _ := by ring

end NavierStokes
