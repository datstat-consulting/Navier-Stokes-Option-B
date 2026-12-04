import AffineDriftCommutator

/-!
# Cutoff drift on an affine time strip

The transported drift commutator acts measurably on a time-dependent
velocity. Small amplitude and divergence of the cutoff drift give
small residual in the momentum time norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

private theorem velocityScalarTower : IsScalarTower ℝ ℂ C³ :=
  IsScalarTower.restrictScalars ℝ ℂ C³

/-- The physical channel operator in the affine frame with an expanding mask. -/
noncomputable def transportedAffineProjectedShortTimeAntiWick (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³) (m : ℕ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) : Packet →L[ℝ] Packet :=
  affineProjectedShortTimeAntiWick G (affineAntiWickWindow A ψ)
    (affineAntiWickWindow_normalized A hdet ψ hψ) (affineExpandingAntiWickMask A m)
    (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)

section Continuity

variable {X : Type*} [TopologicalSpace X] {A : X → V ≃L[ℝ] V}
  (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
  (hA : Continuous (fun t => (A t).toContinuousLinearMap))
  (hI : Continuous (fun t => (A t).symm.toContinuousLinearMap))
  {L I : ℝ}
  (hL : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
  (hInv : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
  (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)

include hA hI hL hInv

private theorem continuous_transportedVectorNegative {s : ℝ} (hs : 0 ≤ s)
    {z : X → Packet} (hz : Continuous z) :
    Continuous (fun t => vectorNegativeBesselAntiWick (affineAntiWickWindow (A t) ψ)
      (affineAntiWickWindow_normalized (A t) (hdet t) ψ hψ) s hs
      (affineExpandingAntiWickMask (A t) m) (measurable_affineExpandingAntiWickMask (A t) m)
      (abs_affineExpandingAntiWickMask_le (A t) m) (z t)) := by
  have h₁ := @continuous_negativeBesselAffinePullback C³ _ _ _ X _ s hs
    (fun t => (A t).symm) (fun t => affine_frame_det_symm_eq_one (A t) (hdet t)) hI L
    (fun t => by simpa only [ContinuousLinearEquiv.symm_symm] using hL t) z hz
  have h₂ := (expandingVectorNegativeBesselAntiWick ψ hψ s hs m).continuous.comp h₁
  have h₃ := @continuous_negativeBesselAffinePullback C³ _ _ _ X _ s hs
    A hdet hA I hInv _ h₂
  change Continuous (fun t => movingVectorNegativeBesselAntiWick ψ hψ s hs (A t) (hdet t) m (z t)) at h₃
  have heq (t : X) :
      movingVectorNegativeBesselAntiWick ψ hψ s hs (A t) (hdet t) m =
        vectorNegativeBesselAntiWick (affineAntiWickWindow (A t) ψ)
          (affineAntiWickWindow_normalized (A t) (hdet t) ψ hψ) s hs
          (affineExpandingAntiWickMask (A t) m) (measurable_affineExpandingAntiWickMask (A t) m)
          (abs_affineExpandingAntiWickMask_le (A t) m) :=
    movingVectorNegativeBesselAntiWick_eq_transported ψ hψ s hs (A t) (hdet t) m
  simpa only [heq] using h₃

private theorem continuous_transportedVectorShort {z : X → Packet} (hz : Continuous z) :
    Continuous (fun t => vectorShortTimeAntiWick (affineAntiWickWindow (A t) ψ)
      (affineAntiWickWindow_normalized (A t) (hdet t) ψ hψ)
      (affineExpandingAntiWickMask (A t) m) (measurable_affineExpandingAntiWickMask (A t) m)
      (abs_affineExpandingAntiWickMask_le (A t) m) (z t)) := by
  let S : Packet →L[ℝ] Packet := @physicalFourierSobolevCLM C³ _ _ _ velocityScalarTower 0 le_rfl
  have hJ : Continuous (fun t => negativeBesselSnapshot 0 le_rfl (z t)) :=
    (continuous_negativeBesselSnapshot (F := C³) 0 le_rfl).comp hz
  have hc := S.continuous.comp
    (continuous_transportedVectorNegative hdet hA hI hL hInv m ψ hψ le_rfl hJ)
  have hphys (u : Packet) : S (negativeBesselSnapshot 0 le_rfl u) = u := by
    have hu : RepresentsFourierSobolev 0 u (negativeBesselSnapshot 0 le_rfl u) := by
      simpa only [neg_zero] using represents_negativeBesselSnapshot 0 le_rfl u
    exact (hu.eq_physical le_rfl).symm
  simp only [Function.comp_def, vectorNegativeBesselAntiWick_apply_snapshot, hphys] at hc
  exact hc

variable {G : X → C³ ≃L[ℂ] C³}
  (hG : Continuous (fun t => (G t).toContinuousLinearMap))
  (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))

omit hA hI hL hInv in
include hG hGi in
private theorem continuous_affinePhysicalLeray_apply {z : X → Packet} (hz : Continuous z) :
    Continuous (fun t => affinePhysicalLeray (G t) (z t)) := by
  let T := Lp.fourierTransformₗᵢ V C³
  have hP : Continuous (fun t => affineBesselLerayCoordinate (G t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      tendsto_affineBesselLerayCoordinate (hG.tendsto t) (hGi.tendsto t)
  exact T.symm.continuous.comp (hP.clm_apply (T.continuous.comp hz))

include hG hGi in
theorem continuous_transportedAffineProjectedShortTimeAntiWick {z : X → Packet}
    (hz : Continuous z) :
    Continuous (fun t => transportedAffineProjectedShortTimeAntiWick
      (A t) (hdet t) (G t) m ψ hψ (z t)) :=
  continuous_affinePhysicalLeray_apply hG hGi
    (continuous_transportedVectorShort hdet hA hI hL hInv m ψ hψ
      (continuous_affinePhysicalLeray_apply hG hGi hz))

set_option maxHeartbeats 600000 in
include hG hGi in
/-- Joint continuity in the frames, cutoff coefficients, and physical
    velocity for the transported drift commutator. -/
theorem continuous_transportedAffineBesselDriftCommutator_of_pointwise_bounds {σ : ℝ} (hσ : 1 ≤ σ)
    {ρ : X → Fin 3 → 𝓢(V, ℝ)} (hρ : Continuous ρ) {M B : X → ℝ}
    (hM : ∀ t, 0 ≤ M t) (hB : ∀ t, 0 ≤ B t) (hbound : ∀ t i x, |ρ t i x| ≤ M t)
    (hdiv : ∀ t x, |schwartzDriftDivergence (ρ t) x| ≤ B t)
    {z : X → Packet} (hz : Continuous z) :
    Continuous (fun t => transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
      (ρ t) (hM t) (hB t) (hbound t) (hdiv t) (z t)) := by
  let T (t : X) := besselSchwartzDrift σ hσ (ρ t) (hM t) (hB t) (hbound t) (hdiv t)
  let W (t : X) := affineAntiWickWindow (A t) ψ
  let hW (t : X) := affineAntiWickWindow_normalized (A t) (hdet t) ψ hψ
  let a (t : X) := affineExpandingAntiWickMask (A t) m
  let ha (t : X) := measurable_affineExpandingAntiWickMask (A t) m
  let hb (t : X) := abs_affineExpandingAntiWickMask_le (A t) m
  let Q₀ (t : X) := affineProjectedShortTimeAntiWick (G t) (W t) (hW t) (a t) (ha t) (hb t)
  let Qσ (t : X) := affineProjectedNegativeBesselAntiWick (G t) (W t) (hW t) σ
    (zero_le_one.trans hσ) (a t) (ha t) (hb t)
  have hT {u : X → Packet} (hu : Continuous u) : Continuous (fun t => T t (u t)) :=
    continuous_besselSchwartzDrift_apply_of_pointwise_bounds hσ hρ hM hB hbound hdiv hu
  have h₀ {u : X → Packet} (hu : Continuous u) : Continuous (fun t => Q₀ t (u t)) :=
    continuous_transportedAffineProjectedShortTimeAntiWick hdet hA hI hL hInv m ψ hψ hG hGi hu
  have hP : Continuous (fun t => affineBesselLerayCoordinate (G t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      tendsto_affineBesselLerayCoordinate (hG.tendsto t) (hGi.tendsto t)
  have hneg {u : X → Packet} (hu : Continuous u) : Continuous (fun t => Qσ t (u t)) :=
    hP.clm_apply (continuous_transportedVectorNegative hdet hA hI hL hInv m ψ hψ
      (zero_le_one.trans hσ) (hP.clm_apply hu))
  change Continuous (fun t => T t (Q₀ t (z t)) - Qσ t (T t (z t)))
  exact (hT (h₀ hz)).sub (hneg (hT hz))

include hG hGi in
theorem continuous_transportedAffineBesselDriftCommutator {σ : ℝ} (hσ : 1 ≤ σ)
    {ρ : X → Fin 3 → 𝓢(V, ℝ)} (hρ : Continuous ρ) {M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hbound : ∀ t i x, |ρ t i x| ≤ M)
    (hdiv : ∀ t x, |schwartzDriftDivergence (ρ t) x| ≤ B)
    {z : X → Packet} (hz : Continuous z) :
    Continuous (fun t => transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
      (ρ t) hM hB (hbound t) (hdiv t) (z t)) :=
  continuous_transportedAffineBesselDriftCommutator_of_pointwise_bounds hdet hA hI hL hInv
    m ψ hψ hG hGi hσ hρ (fun _ => hM) (fun _ => hB) hbound hdiv hz

end Continuity

theorem affineBesselPullbackBound_le {s : ℝ} (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) {B : ℝ} (hB : ‖A.symm.toContinuousLinearMap‖ ≤ B) :
    affineBesselPullbackBound s A ≤ (max 1 B ^ (2 : ℕ)) ^ (s / 2) := by
  unfold affineBesselPullbackBound
  exact Real.rpow_le_rpow (by positivity)
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl hB) 2) (by positivity)

/-- A common bound on the two frames gives a single drift estimate
    for all time slices, velocities, and mask indices. -/
theorem exists_uniform_norm_transportedAffineBesselDriftCommutator_le {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (L I P : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
      (G : C³ ≃L[ℂ] C³) (m : ℕ) (ρ : Fin 3 → 𝓢(V, ℝ)) (M B : ℝ)
      (hM : 0 ≤ M) (hB : 0 ≤ B) (hρ : ∀ i x, |ρ i x| ≤ M)
      (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B),
      ‖A.toContinuousLinearMap‖ ≤ L → ‖A.symm.toContinuousLinearMap‖ ≤ I →
      ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ ≤ P →
      ‖transportedAffineBesselDriftCommutator σ hσ A hdet G m ψ hψ ρ hM hB hρ hdiv‖ ≤
        C * ((3 * (2 * Real.pi)) * M + B) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_transportedAffineBesselDriftCommutator_le hσ ψ hψ
  let C := P ^ 2 * (1 + (max 1 I ^ (2 : ℕ)) ^ (σ / 2) * (C₀ * (max 1 L ^ (2 : ℕ)) ^ (σ / 2)))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro A hdet G m ρ M B hM hB hρ hdiv hL hI hG
  refine (hC₀ A hdet G m ρ M B hM hB hρ hdiv).trans ?_
  have hs := zero_le_one.trans hσ
  have hPull := affineBesselPullbackBound_le hs A hI
  have hPullInv := affineBesselPullbackBound_le hs A.symm (by
    simpa only [ContinuousLinearEquiv.symm_symm] using hL)
  dsimp only [C]
  unfold affineBesselPullbackBound at hPull hPullInv ⊢
  gcongr

section TimeNorm

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} {σ : ℝ} (hσ : 1 ≤ σ)
  {A : X → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
  (hA : Continuous (fun t => (A t).toContinuousLinearMap))
  (hI : Continuous (fun t => (A t).symm.toContinuousLinearMap))
  {G : X → C³ ≃L[ℂ] C³}
  (hG : Continuous (fun t => (G t).toContinuousLinearMap))
  (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
  {L I : ℝ} (hL : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
  (hInv : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
  (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
  {ρ : X → Fin 3 → 𝓢(V, ℝ)} (hρ : Continuous ρ)
  {z : X → Packet}

include hA hI hG hGi hL hInv hρ

section Pointwise

variable {M B : X → ℝ} (hM : ∀ t, 0 ≤ M t) (hB : ∀ t, 0 ≤ B t)
  (hbound : ∀ t i x, |ρ t i x| ≤ M t)
  (hdiv : ∀ t x, |schwartzDriftDivergence (ρ t) x| ≤ B t)

set_option maxRecDepth 2000 in
theorem aestronglyMeasurable_transportedAffineBesselDriftCommutator_of_pointwise_bounds
    (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun t =>
      transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
        (ρ t) (hM t) (hB t) (hbound t) (hdiv t) (z t)) μ := by
  let F (p : X × Packet) := transportedAffineBesselDriftCommutator σ hσ
    (A p.1) (hdet p.1) (G p.1) m ψ hψ (ρ p.1) (hM p.1) (hB p.1) (hbound p.1) (hdiv p.1) p.2
  have hF : Continuous F := continuous_transportedAffineBesselDriftCommutator_of_pointwise_bounds
    (A := fun (p : X × Packet) => A p.1) (G := fun (p : X × Packet) => G p.1)
    (ρ := fun (p : X × Packet) => ρ p.1)
    (fun p : X × Packet => hdet p.1) (hA.comp continuous_fst) (hI.comp continuous_fst)
    (fun p => hL p.1) (fun p => hInv p.1) m ψ hψ
    (hG.comp continuous_fst) (hGi.comp continuous_fst) hσ (hρ.comp continuous_fst)
    (fun p => hM p.1) (fun p => hB p.1) (fun p => hbound p.1) (fun p => hdiv p.1) continuous_snd
  have hpair : AEStronglyMeasurable (fun t : X => (t, z t)) μ :=
    (aestronglyMeasurable_id (μ := μ)).prodMk hz
  simpa only [F, Function.comp_apply] using hF.comp_aestronglyMeasurable hpair

/-- Hölder's inequality passes the pointwise operator estimate to the
    time norm with a time-dependent majorant. -/
theorem memLp_eLpNorm_transportedAffineBesselDriftCommutator_le_of_holder
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] {D : X → ℝ}
    (hD : MemLp D p μ) (hz : MemLp z q μ)
    (hOp : ∀ᵐ t ∂μ,
      ‖transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
        (ρ t) (hM t) (hB t) (hbound t) (hdiv t)‖ ≤ |D t|) :
    let R (t : X) := transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
      (ρ t) (hM t) (hB t) (hbound t) (hdiv t) (z t)
    MemLp R r μ ∧ eLpNorm R r μ ≤ eLpNorm D p μ * eLpNorm z q μ := by
  intro R
  have hR : AEStronglyMeasurable R μ :=
    aestronglyMeasurable_transportedAffineBesselDriftCommutator_of_pointwise_bounds hσ hdet
      hA hI hG hGi hL hInv m ψ hψ hρ hM hB hbound hdiv hz.aestronglyMeasurable
  have hle : ∀ᵐ t ∂μ, ‖R t‖ ≤ ‖(D • z) t‖ := by
    filter_upwards [hOp] with t ht
    change ‖R t‖ ≤ ‖D t • z t‖
    rw [norm_smul, Real.norm_eq_abs]
    exact ContinuousLinearMap.le_of_opNorm_le _ ht (z t)
  exact ⟨(hz.smul hD).of_le hR hle, (eLpNorm_mono_ae hle).trans
    (eLpNorm_smul_le_mul_eLpNorm hz.aestronglyMeasurable hD.aestronglyMeasurable)⟩

end Pointwise

variable {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hbound : ∀ t i x, |ρ t i x| ≤ M)
  (hdiv : ∀ t x, |schwartzDriftDivergence (ρ t) x| ≤ B)

theorem aestronglyMeasurable_transportedAffineBesselDriftCommutator
    (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun t =>
      transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
        (ρ t) hM hB (hbound t) (hdiv t) (z t)) μ :=
  aestronglyMeasurable_transportedAffineBesselDriftCommutator_of_pointwise_bounds hσ hdet hA hI hG hGi
    hL hInv m ψ hψ hρ (fun _ => hM) (fun _ => hB) hbound hdiv hz

theorem memLp_eLpNorm_transportedAffineBesselDriftCommutator_le {p : ℝ≥0∞}
    (hz : MemLp z p μ) {D : ℝ} (hD : 0 ≤ D)
    (hOp : ∀ᵐ t ∂μ,
      ‖transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
        (ρ t) hM hB (hbound t) (hdiv t)‖ ≤ D) :
    let R (t : X) := transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
      (ρ t) hM hB (hbound t) (hdiv t) (z t)
    MemLp R p μ ∧ eLpNorm R p μ ≤ ENNReal.ofReal D * eLpNorm z p μ := by
  let T (t : X) := transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
    (ρ t) hM hB (hbound t) (hdiv t)
  let R (t : X) := T t (z t)
  have hR : AEStronglyMeasurable R μ :=
    aestronglyMeasurable_transportedAffineBesselDriftCommutator hσ hdet hA hI hG hGi hL hInv
      m ψ hψ hρ hM hB hbound hdiv hz.aestronglyMeasurable
  have hle : ∀ᵐ t ∂μ, ‖R t‖ ≤ ‖(D • z) t‖ := by
    filter_upwards [hOp] with t ht
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hD]
    exact (T t).le_of_opNorm_le ht (z t)
  refine ⟨(hz.const_smul D).of_le hR hle, ?_⟩
  have h := eLpNorm_mono_ae (p := p) hle
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hD] at h

end TimeNorm

/-- On a finite time strip the cutoff drift residual vanishes in
    L^{4/3} along any sequence with bounded L² velocity and uniformly
    vanishing cutoff amplitude and divergence. -/
theorem tendsto_eLpNorm_transportedAffineBesselDriftCommutator_of_memLp_two
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {A : ℕ → X → V ≃L[ℝ] V} (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (hI : ∀ n, Continuous (fun t => (A n t).symm.toContinuousLinearMap))
    {G : ℕ → X → C³ ≃L[ℂ] C³}
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {L I P : ℝ}
    (hL : ∀ n t, ‖(A n t).toContinuousLinearMap‖ ≤ L)
    (hInv : ∀ n t, ‖(A n t).symm.toContinuousLinearMap‖ ≤ I)
    (hGbound : ∀ n t, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ P)
    (m : ℕ → ℕ) {ρ : ℕ → X → Fin 3 → 𝓢(V, ℝ)} (hρ : ∀ n, Continuous (ρ n))
    {M B : ℕ → ℝ} (hM : ∀ n, 0 ≤ M n) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n t i x, |ρ n t i x| ≤ M n)
    (hdiv : ∀ n t x, |schwartzDriftDivergence (ρ n t) x| ≤ B n)
    (hMlim : Tendsto M atTop (𝓝 0)) (hBlim : Tendsto B atTop (𝓝 0))
    {z : ℕ → X → Packet} (hz : ∀ n, MemLp (z n) 2 μ)
    {E : ℝ≥0} (hE : ∀ n, eLpNorm (z n) 2 μ ≤ (E : ℝ≥0∞)) :
    let R (n : ℕ) (t : X) := transportedAffineBesselDriftCommutator σ hσ (A n t) (hdet n t)
      (G n t) (m n) ψ hψ (ρ n t) (hM n) (hB n) (hbound n t) (hdiv n t) (z n t)
    (∀ n, MemLp (R n) (4 / 3) μ) ∧
      Tendsto (fun n => (eLpNorm (R n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  intro R
  have hp : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  obtain ⟨C, hC, hOp⟩ := exists_uniform_norm_transportedAffineBesselDriftCommutator_le hσ ψ hψ L I P
  let D (n : ℕ) := C * ((3 * (2 * Real.pi)) * M n + B n)
  have hD (n : ℕ) : 0 ≤ D n := mul_nonneg hC (add_nonneg (mul_nonneg (by positivity) (hM n)) (hB n))
  have hres (n : ℕ) : MemLp (R n) (4 / 3) μ ∧
      eLpNorm (R n) (4 / 3) μ ≤ ENNReal.ofReal (D n) * eLpNorm (z n) (4 / 3) μ :=
    memLp_eLpNorm_transportedAffineBesselDriftCommutator_le hσ (hdet n) (hA n) (hI n) (hG n) (hGi n)
      (hL n) (hInv n) (m n) ψ hψ (hρ n) (hM n) (hB n) (hbound n) (hdiv n)
      ((hz n).mono_exponent hp) (hD n)
      (Eventually.of_forall fun t => hOp (A n t) (hdet n t) (G n t) (m n) (ρ n t) (M n) (B n)
        (hM n) (hB n) (hbound n t) (hdiv n t) (hL n t) (hInv n t) (hGbound n t))
  refine ⟨fun n => (hres n).1, ?_⟩
  let K : ℝ≥0∞ := (E : ℝ≥0∞) * μ univ ^ (1 / 4 : ℝ)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne
  have htime (n : ℕ) : eLpNorm (z n) (4 / 3) μ ≤ K := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hz n).aestronglyMeasurable
    have hpower : 1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
      norm_num [ENNReal.toReal_div]
    rw [hpower] at h
    exact h.trans (mul_le_mul_left (hE n) _)
  have hDlim : Tendsto D atTop (𝓝 0) := by
    simpa only [D, mul_zero, add_zero] using
      (((hMlim.const_mul (3 * (2 * Real.pi))).add hBlim).const_mul C)
  have hlim : Tendsto (fun n => D n * K.toReal) atTop (𝓝 0) := by
    simpa only [zero_mul] using hDlim.mul_const K.toReal
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Eventually.of_forall fun n => ?_) hlim
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
    ((hres n).2.trans (mul_le_mul_right (htime n) _))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hD n)] at h

end NavierStokes
