import AffineAnnularAdjointInvariant
import AffineAnnularGalerkinSections
import FiniteMeasureContinuousMemLp
import HilbertPaddedGalerkinRange

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- One family of finite smooth annular sections supplies backward
    Galerkin adjoints and their residual-work limit at each admissible
    coercive band-preserving stage. -/
theorem exists_annularGalerkin_adjoints_and_residualWork {K : Set V} (hK : IsCompact K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet),
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧ (∀ n, Vn n ≤ packetFourierBand K) ∧
      (∀ n x, x ∈ Vn n → ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (x : V → C³)) ∧
      ∀ {a b κ : ℝ}, a ≤ b → 0 < κ →
      ∀ (A : ℝ → Packet →L[ℝ] Packet), ContinuousOn A (Icc a b) →
      (∀ t ∈ Icc a b, ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t v⟫_ℝ) →
      (∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, (A t).adjoint v ∈ packetFourierBand K) →
      ∀ φ ∈ packetFourierBand K, ∃ (z : ℝ → Packet) (w : ℕ → ℝ → Packet),
        z b = φ ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) ∧
        (∀ t ∈ Icc a b, z t ∈ packetFourierBand K) ∧
        (∀ n, w n b = Q n φ) ∧
        (∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
          ((hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (w n t)) (Icc a b) t) ∧
        (∀ n t, t ∈ Icc a b → w n t ∈ Vn n) ∧
        ∀ {μ : Measure ℝ}, IsFiniteMeasure μ → (∀ᵐ t ∂μ, t ∈ Icc a b) → ∀ s : ℝ,
        ∀ (r d : ℕ → ℝ → Packet) (r₀ d₀ : ℝ → Packet),
        (∀ n, MemLp (d n) (4 / 3) μ) → MemLp d₀ (4 / 3) μ →
        Tendsto (fun n => (eLpNorm (fun t => d n t - d₀ t) (4 / 3) μ).toReal) atTop (𝓝 0) →
        (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t)) →
        (∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r₀ t) (d₀ t)) →
        Tendsto (fun n => ∫ t, (⟪r n t, w n t⟫_ℂ).re ∂μ) atTop
          (𝓝 (∫ t, (⟪r₀ t, z t⟫_ℂ).re ∂μ)) := by
  obtain ⟨Q, Vn, hfinite, hV, hnorm, hQ, hQadj, hQidem, hband⟩ :=
    exists_annularGalerkinSections hK.isClosed.measurableSet
  refine ⟨Q, Vn, hfinite, hV, ?_, ?_⟩
  · intro n x hx
    exact packetFourierBand_compact_exists_smoothRepresentative hK (hV n hx)
  intro a b κ hab hκ A hA hAcoercive hAband φ hφ
  have hQband (n : ℕ) (v : Packet) (hv : v ∈ packetFourierBand K) :
      Q n v ∈ packetFourierBand K := hV n (hband n v hv)
  have hM : ∀ n, ‖Q n‖ ≤ ((3 : ℝ≥0) : ℝ) := by simpa using hnorm
  obtain ⟨z, hzterm, hz, _hzdecay⟩ := exists_backward_hilbert_adjoint hab hκ.le A hA hAcoercive φ
  have hwexists (n : ℕ) : ∃ w : ℝ → Packet, w b = Q n φ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt w
        ((hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (w t)) (Icc a b) t := by
    let B (t : ℝ) := hilbertPaddedGalerkinOperator (Q n) (A t) κ
    have hB : ContinuousOn B (Icc a b) :=
      (continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)).add continuousOn_const
    have hBcoercive (t : ℝ) (ht : t ∈ Icc a b) (v : Packet) :
        κ * ‖v‖ ^ 2 ≤ ⟪v, B t v⟫_ℝ :=
      hilbertPaddedGalerkinOperator_coercive (Q n) (A t) κ (hQadj n) (hQidem n) (hAcoercive t ht) v
    obtain ⟨w, hwterm, hw, _hwdecay⟩ :=
      exists_backward_hilbert_adjoint hab hκ.le B hB hBcoercive (Q n φ)
    exact ⟨w, hwterm, hw⟩
  choose w hwterm hw using hwexists
  obtain ⟨hzband, hwband⟩ := affine_padded_adjoints_mem_fourierBand hK.isClosed.measurableSet
    hab hκ.le Q hQadj hQidem hQband A hAcoercive hAband z w φ hφ hzterm hwterm hz hw
  have hwsection (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : w n t ∈ Vn n := by
    have hfixed := hilbert_padded_adjoint_fixed_by_projection hab hκ.le (Q n)
      (hQadj n) (hQidem n) A hAcoercive (w n) φ (hwterm n) (hw n) t ht
    have hmem := hband n (w n t) (hwband n t ht)
    exact hfixed ▸ hmem
  refine ⟨z, w, hzterm, hz, hzband, hwterm, hw, hwsection, ?_⟩
  intro μ hμfinite hμ s r d r₀ d₀ hd hd₀ hlimD hr hr₀
  letI : IsFiniteMeasure μ := hμfinite
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology Packet := Lp.SecondCountableTopology
  have hwLp (n : ℕ) : MemLp (w n) 4 μ :=
    memLp_of_continuousOn_compact_support isCompact_Icc hμ
      (fun t ht => (hw n t ht).continuousWithinAt) 4
  have hzLp : MemLp z 4 μ :=
    memLp_of_continuousOn_compact_support isCompact_Icc hμ
      (fun t ht => (hz t ht).continuousWithinAt) 4
  exact tendsto_paddedGalerkin_affineResidualWork_of_band_generator hab hκ Q hM hQ hQadj hQidem
    hK hQband A hA hAcoercive hAband z w φ hφ hzterm hwterm hz hw hμ s
    hwLp hzLp hd hd₀ hlimD hr hr₀

end NavierStokes
