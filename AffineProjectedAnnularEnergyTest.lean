import AffineAnnularEnergyTest
import AffineDriftTimeResidual
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Sobolev control after the moving channel projection

The positive Bessel anti-Wick operator realizes the physical channel
projection at the differentiated order. The bounds for the transported
negative-order operator give a uniform bound by duality.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private theorem norm_realAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) : ‖T.adjoint‖ = ‖T‖ :=
  (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] E)).norm_map T

private theorem aestronglyMeasurable_packetFourierSobolevCoordinate
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : ℝ} (hs : 0 ≤ s)
    {u z : X → Packet} (hu : AEStronglyMeasurable u μ)
    (hz : ∀ᵐ t ∂μ, RepresentsFourierSobolev s (u t) (z t)) : AEStronglyMeasurable z μ := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : MeasurableSpace Packet := borel Packet
  letI : BorelSpace Packet := ⟨rfl⟩
  let hTower : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
  have hP : Continuous (physicalFourierSobolev (F := C³) s hs) :=
    (@physicalFourierSobolevCLM C³ _ _ _ hTower s hs).continuous
  have he := hP.measurableEmbedding (physicalFourierSobolev_injective s hs)
  have hphys : physicalFourierSobolev s hs ∘ z =ᵐ[μ] u :=
    hz.mono fun _ ht => (ht.eq_physical hs).symm
  exact (he.aemeasurable_comp_iff.mp (hu.aemeasurable.congr hphys.symm)).aestronglyMeasurable

/-- Positive Fourier Sobolev coordinate of the moving projected channel. -/
noncomputable def transportedAffineProjectedPositiveBesselAntiWick
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (s : ℝ) (hs : 0 ≤ s) : Packet →L[ℝ] Packet :=
  let P := affineBesselLerayCoordinate G
  let Q := vectorPositiveBesselAntiWick (affineAntiWickWindow A ψ)
    (affineAntiWickWindow_normalized A hdet ψ hψ) s hs (affineExpandingAntiWickMask A m)
    (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
  P.comp (Q.comp P)

theorem RepresentsFourierSobolev.transportedAffineProjected {s : ℝ} (hs : 0 ≤ s)
    {u z : Packet} (hu : RepresentsFourierSobolev s u z)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) :
    RepresentsFourierSobolev s (transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ u)
      (transportedAffineProjectedPositiveBesselAntiWick A hdet G m ψ hψ s hs z) := by
  let W := affineAntiWickWindow A ψ
  let hW := affineAntiWickWindow_normalized A hdet ψ hψ
  let a := affineExpandingAntiWickMask A m
  let ha := measurable_affineExpandingAntiWickMask A m
  let hB := abs_affineExpandingAntiWickMask_le A m
  let zP := affineBesselLerayCoordinate G z
  let Q := vectorPositiveBesselAntiWick W hW s hs a ha hB
  have hzP : affinePhysicalLeray G u = physicalFourierSobolev s hs zP :=
    (hu.affineLeray G).eq_physical hs
  have h := represents_physicalFourierSobolev s hs (Q zP)
  change RepresentsFourierSobolev s (physicalFourierSobolev s hs
    (vectorPositiveBesselAntiWick W hW s hs a ha hB zP)) (Q zP) at h
  rw [physical_vectorPositiveBesselAntiWick, ← hzP] at h
  exact h.affineLeray G

/-- Physical drift commutator on a positive Fourier coordinate.
    The first transport differentiates the projected velocity. -/
noncomputable def transportedAffinePhysicalDriftCommutator (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (ρ : Fin 3 → 𝓢(V, ℝ)) : Packet →L[ℝ] Packet :=
  let D := physicalBesselSchwartzDrift σ hσ ρ
  D.comp (transportedAffineProjectedPositiveBesselAntiWick A hdet G m ψ hψ σ (zero_le_one.trans hσ)) -
    (transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ).comp D

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2200 in
theorem represents_transportedAffinePhysicalDriftCommutator {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (ρ : Fin 3 → 𝓢(V, ℝ))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hρ : ∀ i x, |ρ i x| ≤ M)
    (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    {u z : Packet} (hz : RepresentsFourierSobolev σ u z) :
    RepresentsFourierSobolev (-σ) (transportedAffinePhysicalDriftCommutator σ hσ A hdet G m ψ hψ ρ z)
      (transportedAffineBesselDriftCommutator σ hσ A hdet G m ψ hψ ρ hM hB hρ hdiv u) := by
  let hs := zero_le_one.trans hσ
  let Q₀ := transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ
  let Qpos := transportedAffineProjectedPositiveBesselAntiWick A hdet G m ψ hψ σ hs
  let Qneg := affineProjectedNegativeBesselAntiWick G (affineAntiWickWindow A ψ)
    (affineAntiWickWindow_normalized A hdet ψ hψ) σ hs (affineExpandingAntiWickMask A m)
    (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
  let D := physicalBesselSchwartzDrift σ hσ ρ
  let T := besselSchwartzDrift σ hσ ρ hM hB hρ hdiv
  let J := @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) σ hs
  have hT : T u = J (D z) :=
    besselSchwartzDrift_eq_snapshot_physical hσ ρ hM hB hρ hdiv hz
  have hTQ : T (Q₀ u) = J (D (Qpos z)) :=
    besselSchwartzDrift_eq_snapshot_physical hσ ρ hM hB hρ hdiv
      (hz.transportedAffineProjected hs A hdet G m ψ hψ)
  have hQJ : Qneg (J (D z)) = J (Q₀ (D z)) :=
    affineProjectedNegativeBesselAntiWick_snapshot G _ _ σ hs _ _ _ (D z)
  simp only [transportedAffinePhysicalDriftCommutator, transportedAffineBesselDriftCommutator,
    besselDriftCommutator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
  change RepresentsFourierSobolev (-σ) (D (Qpos z) - Q₀ (D z)) (T (Q₀ u) - Qneg (T u))
  rw [hTQ, hT, hQJ, ← map_sub]
  exact represents_negativeBesselSnapshot σ hs (D (Qpos z) - Q₀ (D z))

set_option maxHeartbeats 500000 in
/-- The bound is uniform over the mask index and over bounded frames
    and inverses, at each fixed nonnegative Sobolev order. -/
theorem exists_uniform_norm_transportedAffineProjectedPositiveBesselAntiWick_le
    {s : ℝ} (hs : 0 ≤ s) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L I K : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
      (G : C³ ≃L[ℂ] C³) (m : ℕ),
      ‖A.toContinuousLinearMap‖ ≤ L → ‖A.symm.toContinuousLinearMap‖ ≤ I →
      ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ ≤ K →
      ‖transportedAffineProjectedPositiveBesselAntiWick A hdet G m ψ hψ s hs‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_expandingVectorNegativeBesselAntiWick_le ψ hψ s hs
  let M := (max 1 I ^ (2 : ℕ)) ^ (s / 2) * ((C₀ : ℝ) * (max 1 L ^ (2 : ℕ)) ^ (s / 2))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨K ^ 2 * M, mul_nonneg (sq_nonneg _) hM, fun A hdet G m hL hI hK => ?_⟩
  let W := affineAntiWickWindow A ψ
  let hW := affineAntiWickWindow_normalized A hdet ψ hψ
  let a := affineExpandingAntiWickMask A m
  let ha := measurable_affineExpandingAntiWickMask A m
  let hB := abs_affineExpandingAntiWickMask_le A m
  let Q := vectorPositiveBesselAntiWick W hW s hs a ha hB
  let N := movingVectorNegativeBesselAntiWick ψ hψ s hs A hdet m
  let P := affineBesselLerayCoordinate G
  have hQN : ‖Q‖ = ‖N‖ := by
    have he := movingVectorNegativeBesselAntiWick_eq_transported ψ hψ s hs A hdet m
    change N = vectorNegativeBesselAntiWick W hW s hs a ha hB at he
    rw [he]
    exact @norm_realAdjoint Packet _ InnerProductSpace.complexToReal _
      (vectorNegativeBesselAntiWick W hW s hs a ha hB)
  have hNm : ‖N‖ ≤ M := by
    let U := negativeBesselAffinePullback (F := C³) s hs A hdet
    let B := negativeBesselAffinePullback (F := C³) s hs A.symm
      (affine_frame_det_symm_eq_one A hdet)
    let T := expandingVectorNegativeBesselAntiWick ψ hψ s hs m
    have hU : ‖U‖ ≤ (max 1 I ^ (2 : ℕ)) ^ (s / 2) :=
      norm_negativeBesselAffinePullback_le_of_inverse_norm_le s hs A hdet hI
    have hB' : ‖B‖ ≤ (max 1 L ^ (2 : ℕ)) ^ (s / 2) :=
      norm_negativeBesselAffinePullback_le_of_inverse_norm_le s hs A.symm
        (affine_frame_det_symm_eq_one A hdet) (by simpa only [ContinuousLinearEquiv.symm_symm] using hL)
    change ‖U.comp (T.comp B)‖ ≤ M
    calc
      _ ≤ ‖U‖ * (‖T‖ * ‖B‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ M := mul_le_mul hU (mul_le_mul (hC₀ m) hB' (norm_nonneg _) C₀.coe_nonneg)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg U).trans hU)
  have hP : ‖P‖ ≤ K := (norm_affineBesselLerayCoordinate_le G).trans hK
  have hQ : ‖Q‖ ≤ M := hQN.trans_le hNm
  change ‖P.comp (Q.comp P)‖ ≤ K ^ 2 * M
  calc
    _ ≤ ‖P‖ * (‖Q‖ * ‖P‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ K * (M * K) := mul_le_mul hP (mul_le_mul hQ hP (norm_nonneg _) hM)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg P).trans hP)
    _ = _ := by ring

section Time

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} {A : X → V ≃L[ℝ] V}
  (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
  (hA : Continuous (fun t => (A t).toContinuousLinearMap))
  (hAi : Continuous (fun t => (A t).symm.toContinuousLinearMap))
  {L I : ℝ} (hL : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
  (hI : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
  {G : X → C³ ≃L[ℂ] C³}
  (hG : Continuous (fun t => (G t).toContinuousLinearMap))
  (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
  (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)

set_option maxHeartbeats 550000 in
include hA hAi hL hI hG hGi in
theorem aestronglyMeasurable_transportedAffineProjectedShortTimeAntiWick
    {u : X → Packet} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable
      (fun t => transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (G t) m ψ hψ (u t)) μ := by
  let F (p : X × Packet) :=
    transportedAffineProjectedShortTimeAntiWick (A p.1) (hdet p.1) (G p.1) m ψ hψ p.2
  have hF : Continuous F := continuous_transportedAffineProjectedShortTimeAntiWick
    (A := fun (p : X × Packet) => A p.1) (G := fun (p : X × Packet) => G p.1)
    (fun p => hdet p.1) (hA.comp continuous_fst) (hAi.comp continuous_fst)
    (fun p => hL p.1) (fun p => hI p.1) m ψ hψ (hG.comp continuous_fst)
    (hGi.comp continuous_fst) continuous_snd
  have hpair : AEStronglyMeasurable (fun t : X => (t, u t)) μ :=
    (aestronglyMeasurable_id (μ := μ)).prodMk hu
  simpa only [F, Function.comp_apply] using hF.comp_aestronglyMeasurable hpair

set_option maxHeartbeats 550000 in
include hA hAi hL hI hG hGi in
/-- The projected trajectory and its positive Bessel coordinate are
    measurable, and the coordinate inherits the time norm. -/
theorem memLp_eLpNorm_transportedAffineProjectedPositiveBesselAntiWick
    {s : ℝ} (hs : 0 ≤ s) {q : ℝ≥0∞}
    {u z : X → Packet} (hu : AEStronglyMeasurable u μ) (hz : MemLp z q μ)
    (hrep : ∀ᵐ t ∂μ, RepresentsFourierSobolev s (u t) (z t))
    {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ t, ‖transportedAffineProjectedPositiveBesselAntiWick (A t) (hdet t)
      (G t) m ψ hψ s hs‖ ≤ C) :
    let y (t : X) := transportedAffineProjectedPositiveBesselAntiWick (A t) (hdet t) (G t) m ψ hψ s hs (z t)
    MemLp y q μ ∧ eLpNorm y q μ ≤ ENNReal.ofReal C * eLpNorm z q μ := by
  intro y
  have hv := aestronglyMeasurable_transportedAffineProjectedShortTimeAntiWick
    hdet hA hAi hL hI hG hGi m ψ hψ hu
  have hy := aestronglyMeasurable_packetFourierSobolevCoordinate hs hv
    (hrep.mono fun t ht => ht.transportedAffineProjected hs (A t) (hdet t) (G t) m ψ hψ)
  have hb : ∀ᵐ t ∂μ, ‖y t‖ ≤ ‖(C • z) t‖ := Eventually.of_forall fun t => by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
    exact (transportedAffineProjectedPositiveBesselAntiWick (A t) (hdet t)
      (G t) m ψ hψ s hs).le_of_opNorm_le (hQ t) (z t)
  refine ⟨(hz.const_smul C).of_le hy hb, ?_⟩
  have hnorm := eLpNorm_mono_ae (p := q) hb
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC] at hnorm

end Time

set_option maxHeartbeats 850000 in
set_option maxRecDepth 2200 in
/-- The projected receiver formed from a spatially localized band
    supplies the positive-order metric test for the vanishing residual. -/
theorem exists_localizedEnergyTest_of_projectedAnnularBand_residual_zero
    {B : Set V} (hB : IsCompact B) (χ : 𝓢(V, ℂ))
    {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n)
    (χE : 𝓢(V, ℂ)) {Rₑ : ℝ} (hRₑ : 1 ≤ Rₑ) {s : ℝ} (hs : 0 ≤ s)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {A : ℕ → X → V ≃L[ℝ] V} {G : ℕ → X → C³ ≃L[ℂ] C³}
    (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (hAi : ∀ n, Continuous (fun t => (A n t).symm.toContinuousLinearMap))
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {L I K : ℝ} (hL : ∀ n t, ‖(A n t).toContinuousLinearMap‖ ≤ L)
    (hI : ∀ n t, ‖(A n t).symm.toContinuousLinearMap‖ ≤ I)
    (hK : ∀ n t, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ K)
    (m : ℕ → ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {w d : ℕ → X → Packet} {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hwBound : ∀ n, ∀ᵐ t ∂μ, ‖w n t‖ ≤ M)
    (hband : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ξ ∉ B → (𝓕 (w n t)) ξ = 0)
    {gInv : ℕ → X → C³ →L[ℂ] C³}
    (hgInv : ∀ n, AEStronglyMeasurable (gInv n) μ) (hgInvBound : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ D)
    (hd : ∀ n, MemLp (d n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    let u (n : ℕ) (t : X) := schwartzCutoffL2
      (dilatedSpatialCutoff χ (R n) (zero_lt_one.trans_le (hR n)).ne') (w n t)
    let v (n : ℕ) (t : X) := transportedAffineProjectedShortTimeAntiWick
      (A n t) (hdet n t) (G n t) (m n) ψ hψ (u n t)
    ∃ test : ℕ → X → Packet,
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s
        (affineLocalizedEnergyVelocity χE Rₑ (zero_lt_one.trans_le hRₑ).ne' (gInv n t) (v n t))
        (test n t)) ∧
      Tendsto (fun n => ∫ t, (⟪d n t, test n t⟫_ℂ).re ∂μ) atTop (𝓝 0) := by
  intro u v
  let hTower : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
  let b : X → ℝ := fun _ => M
  have hb : MemLp b 2 μ := memLp_const M
  have hwp (n : ℕ) : ∀ᵐ t ∂μ, ‖w n t‖ ≤ ‖b t‖ := (hwBound n).mono fun t ht => by
    simpa only [b, Real.norm_of_nonneg hM] using ht
  have hwLp (n : ℕ) : MemLp (w n) 2 μ := hb.of_le (hw n) (hwp n)
  let k := 2 * s
  have hk : 0 ≤ k := mul_nonneg (by norm_num) hs
  obtain ⟨C₀, hC₀, z, hz, hzrep⟩ :=
    @exists_memLp_spatiallyLocalizedBand_fourierSobolevCoordinate
      C³ _ _ _ hTower B hB χ k hk X _ μ 2 R hR w hwLp hband
  obtain ⟨C₁, hC₁, hQ⟩ := exists_uniform_norm_transportedAffineProjectedPositiveBesselAntiWick_le
    hk ψ hψ L I K
  let y (n : ℕ) (t : X) := transportedAffineProjectedPositiveBesselAntiWick
    (A n t) (hdet n t) (G n t) (m n) ψ hψ k hk (z n t)
  have hyrep (n : ℕ) : ∀ᵐ t ∂μ, RepresentsFourierSobolev k (v n t) (y n t) :=
    (hzrep n).mono fun t ht => ht.transportedAffineProjected hk (A n t) (hdet n t) (G n t) (m n) ψ hψ
  have hu (n : ℕ) : AEStronglyMeasurable (u n) μ :=
    (schwartzCutoffL2CLM (F := C³) (dilatedSpatialCutoff χ (R n)
      (zero_lt_one.trans_le (hR n)).ne')).continuous.comp_aestronglyMeasurable (hw n)
  have hy (n : ℕ) : MemLp (y n) 2 μ ∧ eLpNorm (y n) 2 μ ≤ ENNReal.ofReal C₁ * eLpNorm (z n) 2 μ :=
    memLp_eLpNorm_transportedAffineProjectedPositiveBesselAntiWick
      (hdet n) (hA n) (hAi n) (hL n) (hI n) (hG n) (hGi n) (m n) ψ hψ hk
      (hu n) (hz n).1 (hzrep n) hC₁ (fun t => hQ (A n t) (hdet n t) (G n t) (m n) (hL n t) (hI n t) (hK n t))
  have hyBound : ∀ᶠ n in atTop, (eLpNorm (y n) 2 μ).toReal ≤
      (C₁ * C₀) * (eLpNorm b 2 μ).toReal := by
    refine Eventually.of_forall fun n => ?_
    have hzBound := (hz n).2.trans (mul_le_mul_right (eLpNorm_mono_ae (p := 2) (hwp n)) _)
    have hyBound := (hy n).2.trans (mul_le_mul_right hzBound _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁] at hyBound
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.eLpNorm_lt_top.ne) hyBound
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC₁ hC₀)] at h
  let Cχ := SchwartzMap.seminorm ℂ 0 0 χ
  have hCχ : 0 ≤ Cχ := apply_nonneg _ _
  have hvBound (n : ℕ) : ∀ᵐ t ∂μ, ‖v n t‖ ≤ K ^ 2 * (Cχ * M) := by
    refine (hwBound n).mono fun t ht => ?_
    let Q := transportedAffineProjectedShortTimeAntiWick (A n t) (hdet n t) (G n t) (m n) ψ hψ
    let J := ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖
    have hJ : 0 ≤ J := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hQ₀ : ‖Q‖ ≤ J ^ 2 := norm_affineProjectedShortTimeAntiWick_le _ _ _ _ _ _
    have hcap : ‖u n t‖ ≤ Cχ * M :=
      (norm_dilatedSpatialCutoffL2_le χ (R n) (zero_lt_one.trans_le (hR n)).ne' _).trans
        (mul_le_mul_of_nonneg_left ht hCχ)
    exact (Q.le_of_opNorm_le (hQ₀.trans (pow_le_pow_left₀ hJ (hK n t) 2))
      (u n t)).trans (mul_le_mul_of_nonneg_left hcap (sq_nonneg K))
  exact @exists_localizedEnergyTest_realSobolevResidualPairing_zero C³ _ _ _ hTower
    X _ μ χE Rₑ hRₑ s k (K ^ 2 * (Cχ * M)) D ((C₁ * C₀) * (eLpNorm b 2 μ).toReal) hs le_rfl
    (mul_nonneg (sq_nonneg K) (mul_nonneg hCχ hM)) hD v y d gInv hvBound hgInv hgInvBound
    (fun n => (hy n).1) hyrep hyBound hd hlim

end NavierStokes
