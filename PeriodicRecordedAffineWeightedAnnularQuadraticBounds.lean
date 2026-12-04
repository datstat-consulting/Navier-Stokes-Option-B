import PeriodicRecordedAffineWeightedAnnularFirstResidualBound
import AffineCoreMaskedQuadraticTime
import RootActiveWindowCollarConvection

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 3300 in
set_option maxHeartbeats 3200000 in
/-- The four inner quadratic residuals of the material core have a common
    time bound on the actual weighted packet, with the metric of that chart. -/
theorem exists_periodicSampledAnnular_innerQuadratic_bounds
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L I K M₀ : ℝ) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) :
    ∃ C ≥ (0 : ℝ), ∀ {μ : Measure ℝ} [IsFiniteMeasure μ]
      {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure},
      ∀ (_ : SolvesOn (before T) ν u₀ u π) (_ : 0 ≤ ν) (_ : 1 ≤ M) (hab : a ≤ b)
      (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
      (_ : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
      (_ : SolvesAffineChartOn
        (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
      (hvol : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
      (O : Finset WaveVector) (m : V → ℝ) (χ : V → ℝ) (P : Packet →L[ℝ] Packet)
      (n : ℕ) (U : ℝ → Packet) (_ : ContinuousOn U (Icc a b)),
      let J := Icc a b
      let clamp (t : ℝ) : ℝ := projIcc a b hab t
      let A (t : ℝ) := affineEuclideanFrame (F (clamp t))
      let D (t : ℝ) := affineFrameInverseTranspose (F (clamp t))
      let hdet (t : ℝ) : LinearMap.det (A t).toLinearEquiv.toLinearMap = 1 :=
        (det_affineEuclideanFrame_eq _).trans (hvol _ (projIcc a b hab t).property)
      let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
      (∀ t ∈ J, ∀ᵐ y ∂vol, U t y = complexAffineVelocity ((d t).slice (chart y))) →
      (∀ t ∈ J, ‖(affineEuclideanFrame (F t)).toContinuousLinearMap‖ ≤ L) →
      (∀ t ∈ J, ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap‖ ≤ I) →
      (∀ t ∈ J, ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ *
        ‖(affineFrameInverseTranspose (F t)).toContinuousLinearMap‖ ≤ K) →
      (∀ t ∈ J, ‖(d t).inverseMetric‖ ≤ M₀) →
      ∀ {E : ℝ}, 0 ≤ E → (∀ t ∈ J, ‖U t‖ ≤ E) →
      let Q (t : ℝ) := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) (A t) (hdet t) (D t) n
      let W (t : ℝ) := transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (D t) n ψ hψ (U t)
      let Z (t : ℝ) := U t - W t
      let B (t : ℝ) := affineBesselConvectionL1 (D t) (d (clamp t)).inverseMetric
      let R (i : Fin 4) := J.indicator fun t => ![P (Q t (B t (W t) (W t)) - B t (W t) (W t)),
        P (Q t (B t (W t) (Z t))), P (Q t (B t (Z t) (W t))), P (Q t (B t (Z t) (Z t)))] i
      ∀ i, MemLp (R i) (4 / 3) μ ∧
        (eLpNorm (R i) (4 / 3) μ).toReal ≤ (‖P‖ * C * E ^ 2) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hEstimate⟩ := exists_memLp_affineCoreMaskedQuadratic_of_activeWindow ψ hψ L I K M₀ hK hM₀
  refine ⟨C, hC, ?_⟩
  intro μ _ T ν M origin a b u₀ u π hu hν hM hab scale F center hclock hchart hvol
    O m χ P n U hUc J clamp A D hdet d _ hL hI hK' hMetric E hE hU Q W Z B R
  obtain ⟨_, hF, hFi, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  obtain ⟨hA, hAi, hD, hDi⟩ := continuous_periodicSampledAnnular_clampedFrames hab F hF hFi
  change Continuous (fun t => (A t).toContinuousLinearMap) at hA
  change Continuous (fun t => (A t).symm.toContinuousLinearMap) at hAi
  change Continuous (fun t => (D t).toContinuousLinearMap) at hD
  change Continuous (fun t => (D t).symm.toContinuousLinearMap) at hDi
  have hMem (t : ℝ) : clamp t ∈ J := (projIcc a b hab t).property
  have hg : Continuous (fun t => (d (clamp t)).inverseMetric) := by
    change Continuous (fun t => (D t).toContinuousLinearMap.adjoint.comp (D t).toContinuousLinearMap)
    exact (ContinuousLinearMap.adjoint.continuous.comp hD).clm_comp hD
  have hJ : MeasurableSet J := measurableSet_Icc
  have hMetric' : ∀ᵐ t ∂μ.restrict J, ‖(d (clamp t)).inverseMetric‖ ≤ M₀ :=
    (ae_restrict_mem hJ).mono fun t _ => hMetric _ (hMem t)
  have hU' : ∀ᵐ t ∂μ.restrict J, ‖U t‖ ≤ E := (ae_restrict_mem hJ).mono fun t ht => hU t ht
  with_reducible exact
    (hEstimate (μ := μ) hJ P (A := A) hdet hA hAi (fun t => hL _ (hMem t)) (fun t => hI _ (hMem t))
      (G := D) hD hDi (fun t => hK' _ (hMem t)) n (fun t => (d (clamp t)).inverseMetric)
      hg.aestronglyMeasurable hMetric' U (hUc.aestronglyMeasurable hJ) hE hU')

#print axioms exists_periodicSampledAnnular_innerQuadratic_bounds

set_option maxRecDepth 3200 in
set_option maxHeartbeats 2800000 in
/-- The three collar quadratic residuals of the sampled path have physical
    representatives in the output band, with the common stage time bound. -/
theorem exists_periodicSampledAnnular_collarQuadratic_bounds
    {K : Set V} (hK : IsCompact K) (p : 𝓢(V, ℂ))
    (hp : ∀ ξ, ‖p ξ‖ ≤ 1) (hpK : ∀ ξ ∉ K, p ξ = 0)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {L I G₀ M₀ : ℝ} (hG₀ : 0 ≤ G₀) (hM₀ : 0 ≤ M₀) :
    ∃ realize : Packet →L[ℝ] Packet, ∀ {μ : Measure ℝ} [IsFiniteMeasure μ]
      {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure},
      ∀ (_ : SolvesOn (before T) ν u₀ u π) (_ : 0 ≤ ν) (_ : 1 ≤ M) (hab : a ≤ b)
      (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
      (_ : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
      (_ : SolvesAffineChartOn
        (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
      (hvol : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
      (O : Finset WaveVector) (m : V → ℝ) (χ : V → ℝ)
      (n : ℕ) (U : ℝ → Packet) (_ : ContinuousOn U (Icc a b)),
      let J := Icc a b
      let clamp (t : ℝ) : ℝ := projIcc a b hab t
      let A (t : ℝ) := affineEuclideanFrame (F (clamp t))
      let D (t : ℝ) := affineFrameInverseTranspose (F (clamp t))
      let hdet (t : ℝ) : LinearMap.det (A t).toLinearEquiv.toLinearMap = 1 :=
        (det_affineEuclideanFrame_eq _).trans (hvol _ (projIcc a b hab t).property)
      let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
      (∀ t ∈ J, ∀ᵐ y ∂vol, U t y = complexAffineVelocity ((d t).slice (chart y))) →
      (∀ t ∈ J, ‖(affineEuclideanFrame (F t)).toContinuousLinearMap‖ ≤ L) →
      (∀ t ∈ J, ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap‖ ≤ I) →
      (∀ t ∈ J, ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ *
        ‖(affineFrameInverseTranspose (F t)).toContinuousLinearMap‖ ≤ G₀) →
      (∀ t ∈ J, ‖(d t).inverseMetric‖ ≤ M₀) →
      ∀ {E : ℝ}, 0 ≤ E → (∀ t ∈ J, ‖U t‖ ≤ E) →
      let W (t : ℝ) := transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (D t) n ψ hψ (U t)
      let Y (t : ℝ) := affineAnnularVelocity p (W t)
      let C (t : ℝ) := W t - Y t
      let pair (i : Fin 3) := rootMixedConvectionInputs (J.indicator Y) (J.indicator C) i
      let cap (i : Fin 3) := rootMixedConvectionInputs (G₀ ^ 2 * E) (2 * (G₀ ^ 2 * E)) i
      let coord (i : Fin 3) (t : ℝ) := schwartzCutoffL2 p
        (affineBesselConvectionL1 (D t) (d (clamp t)).inverseMetric ((pair i).1 t) ((pair i).2 t))
      let force (i : Fin 3) (t : ℝ) := realize (coord i t)
      ∀ i, (∀ t, force i t ∈ packetFourierBand K ∧
          negativeBesselSnapshot 3 (by norm_num) (force i t) = coord i t) ∧
        MemLp (force i) (4 / 3) μ ∧ (eLpNorm (force i) (4 / 3) μ).toReal ≤
          (‖realize‖ * ((G₀ * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * M₀) *
            ((cap i).1 * (cap i).2)) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  obtain ⟨realize, hEstimate⟩ := exists_rootActiveWindowAnnularCollarConvection hK p hp hpK
  refine ⟨realize, ?_⟩
  intro μ _ T ν M origin a b u₀ u π hu hν hM hab scale F center hclock hchart hvol
    O m χ n U hUc J clamp A D hdet d _ hL hI hG hMetric E hE hU W Y C pair cap coord force
  obtain ⟨_, hF, hFi, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  obtain ⟨hA, hAi, hD, hDi⟩ := continuous_periodicSampledAnnular_clampedFrames hab F hF hFi
  have hMem (t : ℝ) : clamp t ∈ J := (projIcc a b hab t).property
  have hFrame (t : ℝ) : ‖(D t).symm.toContinuousLinearMap‖ * ‖(D t).toContinuousLinearMap‖ ≤ G₀ :=
    hG _ (hMem t)
  have hg : Continuous (fun t => (d (clamp t)).inverseMetric) := by
    change Continuous (fun t => (D t).toContinuousLinearMap.adjoint.comp (D t).toContinuousLinearMap)
    exact (ContinuousLinearMap.adjoint.continuous.comp hD).clm_comp hD
  have hJ : MeasurableSet J := measurableSet_Icc
  have hL' (t : ℝ) : ‖(A t).toContinuousLinearMap‖ ≤ L := hL _ (hMem t)
  have hI' (t : ℝ) : ‖(A t).symm.toContinuousLinearMap‖ ≤ I := hI _ (hMem t)
  have hUmeas : AEStronglyMeasurable U (μ.restrict J) := hUc.aestronglyMeasurable hJ
  have hw : AEStronglyMeasurable W (μ.restrict J) := by
    with_reducible exact
      (aestronglyMeasurable_transportedAffineProjectedShortTimeAntiWick
        (μ := μ.restrict J) (A := A) (G := D) hdet hA hAi hL' hI' hD hDi n ψ hψ hUmeas)
  have hWPoint (t : ℝ) (ht : t ∈ J) : ‖W t‖ ≤ G₀ ^ 2 * E := by
    let Q := transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (D t) n ψ hψ
    have hQ : ‖Q‖ ≤ G₀ ^ 2 :=
      (norm_affineProjectedShortTimeAntiWick_le (D t) (affineAntiWickWindow (A t) ψ)
        (affineAntiWickWindow_normalized (A t) (hdet t) ψ hψ) (affineExpandingAntiWickMask (A t) n)
        (measurable_affineExpandingAntiWickMask (A t) n) (abs_affineExpandingAntiWickMask_le (A t) n)).trans
        (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hFrame t) 2)
    exact (Q.le_of_opNorm_le hQ (U t)).trans (mul_le_mul_of_nonneg_left (hU t ht) (sq_nonneg G₀))
  have hWcap : ∀ᵐ t ∂μ.restrict J, ‖W t‖ ≤ G₀ ^ 2 * E :=
    (ae_restrict_mem hJ).mono fun t ht => hWPoint t ht
  have hMetric' : ∀ᵐ t ∂μ, ‖(d (clamp t)).inverseMetric‖ ≤ M₀ :=
    Eventually.of_forall fun t => hMetric _ (hMem t)
  have hD' : ∀ᵐ t ∂μ, ‖(D t).symm.toContinuousLinearMap‖ * ‖(D t).toContinuousLinearMap‖ ≤ G₀ :=
    Eventually.of_forall hFrame
  with_reducible exact (hEstimate (μ := μ) hJ W hw (mul_nonneg (sq_nonneg G₀) hE) hWcap
    (fun t => (d (clamp t)).inverseMetric) hg.aestronglyMeasurable hM₀ hG₀ hMetric' D hD hDi hD')

#print axioms exists_periodicSampledAnnular_collarQuadratic_bounds

end NavierStokes
