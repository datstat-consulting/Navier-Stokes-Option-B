import HilbertPaddedBoundedConvergence
import AffineMetricCompatibleGalerkin
import AffineDualBandAdjointDecay

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- Metric-compatible finite annular adjoints converge to the continuum
    adjoint with dual-metric decay and the corresponding square estimate. -/
theorem exists_annular_dualMetricGalerkin_continuum {K : Set V} (hK : IsCompact K) :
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
        κ * ‖affineFramePacketDualMetric (F t) x‖ ^ 2 ≤
          ⟪affineFramePacketDualMetric (F t) x,
            affineFramePacketDualMetric (F t) ((A t).adjoint x + (affineFramePacketStretch (F t) (F' t)).adjoint x)⟫_ℝ) →
      ∀ (padding : ℝ) (φ : Packet), φ ∈ packetFourierBand K →
      ∃ (z : ℝ → Packet) (w : ℕ → ℝ → Packet),
        z b = φ ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) ∧
        (∀ t ∈ Icc a b, z t ∈ packetFourierBand K) ∧
        (∀ n, w n b = Q n φ) ∧
        (∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
          ((hilbertPaddedGalerkinOperator (Q n) (A t) padding).adjoint (w n t)) (Icc a b) t) ∧
        (∀ n t, t ∈ Icc a b → w n t ∈ Vn n) ∧
        TendstoUniformlyOn w z atTop (Icc a b) ∧
        (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
          Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) ∧
        (∫ t in a..b, ‖affineFramePacketDualMetric (F t) (z t)‖ ^ 2) ≤
          ‖affineFramePacketDualMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  obtain ⟨Q, Vn, hfinite, hV, hsmooth, hnorm, hlim, hQadj, hQidem, hmem, hcomm⟩ :=
    exists_metricCompatible_annularGalerkinSections hK
  refine ⟨Q, Vn, hfinite, hV, hsmooth, hlim, ?_⟩
  intro a b κ hab hκ A hA hAW F F' hF hgap padding φ hφ
  let W := packetFourierBand K
  letI : CompleteSpace W := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  have hQW (n : ℕ) (x : Packet) (hx : x ∈ W) : Q n x ∈ W := hV n (hmem n x hx)
  obtain ⟨z, hzterm, hz⟩ := exists_backward_hilbert_linear hab A hA φ
  have hzW := hilbert_backward_adjoint_mem_subspace hab W A hA hAW z φ hφ hzterm hz
  have hwexists (n : ℕ) : ∃ y : ℝ → Packet, y b = Q n φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt y
        ((hilbertPaddedGalerkinOperator (Q n) (A t) padding).adjoint (y t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, y t ∈ W) ∧ (∀ t ∈ Icc a b, Q n (y t) = y t) := by
    obtain ⟨y, hyterm, hy, hyW, hyQ, _hdecay, _hsquare⟩ :=
      exists_affineFrame_dualBand_adjoint_decay hab hκ W (Q n) (hQadj n) (hQidem n)
        (hQW n) (hcomm n) A hA padding hAW F F' hF
        (fun t ht x hx _ => hgap t ht x hx) (Q n φ) (hQW n φ hφ) (hQidem n φ)
    exact ⟨y, hyterm, hy, hyW, hyQ⟩
  choose w hwterm hw hwW hwQ using hwexists
  have hwV (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : w n t ∈ Vn n :=
    (hwQ n t ht) ▸ hmem n (w n t) (hwW n t ht)
  have hM : ∀ n, ‖Q n‖ ≤ ((3 : ℝ≥0) : ℝ) := by simpa using hnorm
  have hconv : TendstoUniformlyOn w z atTop (Icc a b) :=
    tendstoUniformlyOn_paddedGalerkin_adjoints_of_bounded_generator hab Q hM hlim hQadj
      A hA z w φ hzterm hwterm hz hw
  let G (t : ℝ) := affineFramePacketDualMetric (F t)
  let G' (t : ℝ) := affineFramePacketDualMetricDerivative (F' t)
  let S (t : ℝ) := -(affineFramePacketStretch (F t) (F' t)).adjoint
  let f (t : ℝ) := (A t).adjoint (z t) - S t (z t)
  have hG (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt G (G' t) (Icc a b) t :=
    (affineFramePacketDualMetric_hasDerivWithinAt (hF t ht)).1
  have hz' (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt z (S t (z t) + f t) (Icc a b) t := by
    convert hz t ht using 1 <;> dsimp only [f] <;> abel
  have hcancel (t : ℝ) (ht : t ∈ Icc a b) : G' t (z t) + G t (S t (z t)) = 0 := by
    simpa only [S, ContinuousLinearMap.neg_apply] using
      (affineFramePacketDualMetric_hasDerivWithinAt (hF t ht)).2 (z t)
  have hgap' (t : ℝ) (ht : t ∈ Icc a b) : κ * ‖G t (z t)‖ ^ 2 ≤ ⟪G t (z t), G t (f t)⟫_ℝ := by
    simpa only [f, S, ContinuousLinearMap.neg_apply, sub_neg_eq_add] using hgap t ht (z t) (hzW t ht)
  obtain ⟨hdecay, hsquare⟩ := movingMetric_backward_decay_and_square hab hκ G G' S z f hG hz' hcancel hgap'
  refine ⟨z, w, hzterm, hz, hzW, hwterm, hw, hwV, hconv, ?_, ?_⟩
  · intro t ht
    simpa only [G, hzterm] using hdecay t ht
  · simpa only [G, hzterm] using hsquare

end NavierStokes
