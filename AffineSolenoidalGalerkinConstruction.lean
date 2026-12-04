import AffineSolenoidalBandProjection
import AffinePaddedGalerkinResidualWork
import HilbertPaddedGalerkinInvariant
import HilbertPaddedGalerkinRange
import FiniteMeasureContinuousMemLp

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
/-- Smooth Euclidean-solenoidal annular sections support backward
    Galerkin adjoints and their residual-work limit when the generator
    preserves the solenoidal band. -/
theorem exists_solenoidalAnnularGalerkin_adjoints_and_residualWork
    {K : Set V} (hK : IsCompact K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet),
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧
      (∀ n, Vn n ≤ annularEuclideanSolenoidalBand K) ∧
      (∀ n x, x ∈ Vn n →
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) x = x ∧
        ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (x : V → C³)) ∧
      ∀ {a b κ : ℝ}, a ≤ b → 0 < κ →
      ∀ (A : ℝ → Packet →L[ℝ] Packet), ContinuousOn A (Icc a b) →
      (∀ t ∈ Icc a b, ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t v⟫_ℝ) →
      (∀ t ∈ Icc a b, ∀ v ∈ annularEuclideanSolenoidalBand K,
        (A t).adjoint v ∈ annularEuclideanSolenoidalBand K) →
      ∀ φ ∈ annularEuclideanSolenoidalBand K, ∃ (z : ℝ → Packet) (w : ℕ → ℝ → Packet),
        z b = φ ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) ∧
        (∀ t ∈ Icc a b, z t ∈ annularEuclideanSolenoidalBand K) ∧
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
  obtain ⟨Q, Vn, hfinite, hV, hsmooth, hnorm, hQ, hQadj, hQidem, hmem, hQband⟩ :=
    exists_solenoidalAnnularGalerkinSections_preserveBand hK
  refine ⟨Q, Vn, hfinite, hV, hsmooth, ?_⟩
  intro a b κ hab hκ A hA hAcoercive hAW φ hφ
  let W := annularEuclideanSolenoidalBand K
  letI : CompleteSpace W := (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  have hQW (n : ℕ) (v : Packet) (hv : v ∈ W) : Q n v ∈ W := hV n (hmem n v hv)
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
  obtain ⟨hzW, hwW⟩ := hilbert_padded_adjoints_mem_invariant_subspace hab hκ.le W
    Q hQadj hQidem hQW A hAcoercive hAW z w φ hφ hzterm hwterm hz hw
  have hwsection (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : w n t ∈ Vn n := by
    have hfixed := hilbert_padded_adjoint_fixed_by_projection hab hκ.le (Q n)
      (hQadj n) (hQidem n) A hAcoercive (w n) φ (hwterm n) (hw n) t ht
    exact hfixed ▸ hmem n (w n t) (hwW n t ht)
  refine ⟨z, w, hzterm, hz, hzW, hwterm, hw, hwsection, ?_⟩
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
  have hbandW (n : ℕ) : ∀ᵐ t ∂μ, w n t ∈ packetFourierBand K :=
    hμ.mono (fun t ht => (mem_annularEuclideanSolenoidalBand.mp (hwW n t ht)).1)
  have hbandZ : ∀ᵐ t ∂μ, z t ∈ packetFourierBand K :=
    hμ.mono (fun t ht => (mem_annularEuclideanSolenoidalBand.mp (hzW t ht)).1)
  exact tendsto_paddedGalerkin_affineResidualWork hab hκ Q hM hQ hQadj hQidem
    A hA hAcoercive z w φ hzterm hwterm hz hw hμ hK s hwLp hzLp hbandW hbandZ
    hd hd₀ hlimD hr hr₀

end NavierStokes
