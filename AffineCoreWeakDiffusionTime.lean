import AffineCoreWeakDiffusion
import RootPressureFreeStressActiveWindow

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 1750000 in
set_option maxRecDepth 2400 in
/-- On the child's active window, the order-minus-three diffusion error
    uses the physical snapshot cap. -/
theorem memLp_affineCoreWeakDiffusion_of_activeWindow
    {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ} (hJ : MeasurableSet J)
    (P : Packet →L[ℝ] Packet) {A : ℝ → V ≃L[ℝ] V}
    (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun t => (A t).toContinuousLinearMap)
    (hAi : Continuous fun t => (A t).symm.toContinuousLinearMap)
    {L I K N E : ℝ} (hL : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
    (hI : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I) (hN : 0 ≤ N) (hE : 0 ≤ E)
    {G : ℝ → C³ ≃L[ℂ] C³} (hG : Continuous fun t => (G t).toContinuousLinearMap)
    (hGi : Continuous fun t => (G t).symm.toContinuousLinearMap)
    (hK : ∀ t, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ K)
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (u : ℝ → Packet) (hu : AEStronglyMeasurable u (μ.restrict J))
    (hU : ∀ᵐ t ∂μ.restrict J, ‖u t‖ ≤ E) :
    let Q (t : ℝ) := transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (G t) m ψ hψ
    let Qn (t : ℝ) := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) (A t) (hdet t) (G t) m
    let D (t : ℝ) (v : Packet) := affineBesselMetricDiffusion 2 (by norm_num) (A t) (𝓕 v)
    let F := J.indicator fun t => P (D t (Q t (u t)) - Qn t (D t (u t)))
    (∀ t, ‖Qn t‖ ≤ N) →
    MemLp F (4 / 3) μ ∧ (eLpNorm F (4 / 3) μ).toReal ≤
      ‖P‖ * ((K ^ 2 + N) * ((2 * Real.pi) ^ 2 * (3 * I ^ 2)) * E) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  intro Q Qn D F hQn
  let S (t : ℝ) := D t (Q t (u t)) - Qn t (D t (u t))
  let C := ‖P‖ * ((K ^ 2 + N) * ((2 * Real.pi) ^ 2 * (3 * I ^ 2)) * E)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hW : AEStronglyMeasurable (fun t => Q t (u t)) (μ.restrict J) :=
    aestronglyMeasurable_transportedAffineProjectedShortTimeAntiWick hdet hA hAi hL hI hG hGi m ψ hψ hu
  have hD : Continuous (fun x : ℝ × Packet => D x.1 x.2) :=
    ((continuous_affineBesselMetricDiffusion (by norm_num : (1 : ℝ) ≤ 2) hAi).comp continuous_fst).clm_apply
      ((Lp.fourierTransformₗᵢ V C³).continuous.comp continuous_snd)
  have hKernel : Continuous (fun x : ℝ × Packet => Qn x.1 x.2) :=
    continuous_movingProjectedNegativeBesselAntiWick_apply ψ hψ (by norm_num : (0 : ℝ) ≤ 3)
      (X := ℝ × Packet) (A := fun x => A x.1) (D := fun x => G x.1) (z := Prod.snd)
      (fun x => hdet x.1) (hA.comp continuous_fst) (hAi.comp continuous_fst) (fun x => hL x.1)
      (fun x => hI x.1) (hG.comp continuous_fst) (hGi.comp continuous_fst) m continuous_snd
  have ht : AEStronglyMeasurable (id : ℝ → ℝ) (μ.restrict J) := continuous_id.aestronglyMeasurable
  have eval {f : ℝ × Packet → Packet} (hf : Continuous f) {w : ℝ → Packet}
      (hw : AEStronglyMeasurable w (μ.restrict J)) : AEStronglyMeasurable (fun t => f (t, w t)) (μ.restrict J) := by
    simpa only [Function.comp_apply, id_eq] using hf.comp_aestronglyMeasurable (ht.prodMk hw)
  have hS : AEStronglyMeasurable S (μ.restrict J) := (eval hD hW).sub (eval hKernel (eval hD hu))
  have hPoint : ∀ᵐ t ∂μ.restrict J, ‖P (S t)‖ ≤ C := hU.mono fun t hUt => by
    have hQ : ‖Q t‖ ≤ K ^ 2 :=
      (norm_affineProjectedShortTimeAntiWick_le (G t) (affineAntiWickWindow (A t) ψ)
        (affineAntiWickWindow_normalized (A t) (hdet t) ψ hψ) (affineExpandingAntiWickMask (A t) m)
        (measurable_affineExpandingAntiWickMask (A t) m) (abs_affineExpandingAntiWickMask_le (A t) m)).trans
        (pow_le_pow_left₀ (by positivity) (hK t) 2)
    have hInv := pow_le_pow_left₀ (norm_nonneg _) (hI t) 2
    have hRaw := (norm_affineCoreWeakDiffusionCommutator_le (A t) (hdet t) (G t) m ψ hψ (u t)).1
    have hDiff := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv (by norm_num : (0 : ℝ) ≤ 3))
      (sq_nonneg (2 * Real.pi))
    have hWork := mul_le_mul (mul_le_mul (add_le_add hQ (hQn t)) hDiff (by positivity) (by positivity))
      hUt (norm_nonneg _) (by positivity)
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hRaw.trans hWork) (norm_nonneg P))
  have hLp : MemLp (fun t => P (S t)) (4 / 3) (μ.restrict J) :=
    MemLp.of_bound (P.continuous.comp_aestronglyMeasurable hS) C hPoint
  refine ⟨(memLp_indicator_iff_restrict hJ).mpr hLp, ?_⟩
  change (eLpNorm (J.indicator fun t => P (S t)) (4 / 3) μ).toReal ≤ _
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hJ]
  have h := norm_toLp_fourThirds_le_of_supportedCap (J := (univ : Set ℝ))
    MeasurableSet.univ hLp hC (by simpa only [indicator_univ] using hPoint)
  simpa only [Lp.norm_toLp, Measure.restrict_apply_univ, C] using h

end NavierStokes
