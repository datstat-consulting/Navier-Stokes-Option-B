import AffineCoreInternalConvection
import AffineProjectedAnnularEnergyTest
import RootActiveWindowMaskedConvection

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2400 in
/-- The four inner quadratic sectors use the same moving projected
    anti-Wick operator as the child core equation. The bound is uniform
    in the mask index and uses only the localized input's snapshot cap. -/
theorem exists_memLp_affineCoreMaskedQuadratic_of_activeWindow
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L I K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ} (_ : MeasurableSet J)
      (P : Packet →L[ℝ] Packet)
      {A : ℝ → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
      (_ : Continuous fun t => (A t).toContinuousLinearMap)
      (_ : Continuous fun t => (A t).symm.toContinuousLinearMap)
      (_ : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L) (_ : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
      {G : ℝ → C³ ≃L[ℂ] C³}
      (_ : Continuous fun t => (G t).toContinuousLinearMap)
      (_ : Continuous fun t => (G t).symm.toContinuousLinearMap)
      (_ : ∀ t, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ K)
      (m : ℕ) (gInv : ℝ → C³ →L[ℂ] C³)
      (_ : AEStronglyMeasurable gInv (μ.restrict J)) (_ : ∀ᵐ t ∂μ.restrict J, ‖gInv t‖ ≤ M)
      (u : ℝ → Packet) (_ : AEStronglyMeasurable u (μ.restrict J))
      {E : ℝ} (_ : 0 ≤ E) (_ : ∀ᵐ t ∂μ.restrict J, ‖u t‖ ≤ E),
      let Q (t : ℝ) := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) (A t) (hdet t) (G t) m
      let W (t : ℝ) := transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (G t) m ψ hψ (u t)
      let Z (t : ℝ) := u t - W t
      let B (t : ℝ) := affineBesselConvectionL1 (G t) (gInv t)
      let R (i : Fin 4) := J.indicator fun t => ![P (Q t (B t (W t) (W t)) - B t (W t) (W t)),
        P (Q t (B t (W t) (Z t))), P (Q t (B t (Z t) (W t))), P (Q t (B t (Z t) (Z t)))] i
      ∀ i, MemLp (R i) (4 / 3) μ ∧ (eLpNorm (R i) (4 / 3) μ).toReal ≤ (‖P‖ * C * E ^ 2) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  have h₃ : (0 : ℝ) ≤ 3 := by norm_num
  obtain ⟨C₀, hC₀⟩ := exists_norm_expandingVectorNegativeBesselAntiWick_le ψ hψ 3 h₃
  let aL := (max 1 L ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
  let aI := (max 1 I ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
  let N := K ^ 2 * (aI * ((C₀ : ℝ) * aL))
  let D := K * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm)) * M
  let C := (N + 1) * D * (1 + K ^ 2) ^ 2
  have hN : 0 ≤ N := by dsimp only [N, aI, aL]; positivity
  have hD : 0 ≤ D := by dsimp only [D, inverseBesselWeightTwoNorm]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro μ _ J hJ P A hdet hA hAi hL hI G hG hGi hKg m gInv hg hgm u hu E hE hU Q W Z B R i
  have hQb (t : ℝ) : ‖Q t‖ ≤ N := by
    have hf := affineBesselPullbackBound_le h₃ (A t) (hI t)
    have hi := affineBesselPullbackBound_le h₃ (A t).symm
      (by simpa only [ContinuousLinearEquiv.symm_symm] using hL t)
    have hPos : 0 ≤ affineBesselPullbackBound 3 (A t).symm := by unfold affineBesselPullbackBound; positivity
    have hInner : ‖movingVectorNegativeBesselAntiWick ψ hψ 3 h₃ (A t) (hdet t) m‖ ≤ aI * (C₀ * aL) :=
      (norm_movingVectorNegativeBesselAntiWick_le ψ hψ 3 h₃ (A t) (hdet t) m).trans
        (mul_le_mul hf (mul_le_mul (hC₀ m) hi hPos C₀.coe_nonneg)
          (mul_nonneg (norm_nonneg _) hPos) (by dsimp only [aI]; positivity))
    exact (norm_movingProjectedNegativeBesselAntiWick_le ψ hψ 3 h₃ (A t) (hdet t) (G t) m).trans
      (mul_le_mul (pow_le_pow_left₀ (by positivity) (hKg t) 2) hInner (norm_nonneg _) (sq_nonneg K))
  have hW : AEStronglyMeasurable W (μ.restrict J) :=
    aestronglyMeasurable_transportedAffineProjectedShortTimeAntiWick hdet hA hAi hL hI hG hGi m ψ hψ hu
  have hZ : AEStronglyMeasurable Z (μ.restrict J) := hu.sub hW
  have hQ₀ (t : ℝ) : ‖transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (G t) m ψ hψ‖ ≤ K ^ 2 :=
    (norm_affineProjectedShortTimeAntiWick_le (G t) (affineAntiWickWindow (A t) ψ)
      (affineAntiWickWindow_normalized (A t) (hdet t) ψ hψ) (affineExpandingAntiWickMask (A t) m)
      (measurable_affineExpandingAntiWickMask (A t) m) (abs_affineExpandingAntiWickMask_le (A t) m)).trans
      (pow_le_pow_left₀ (by positivity) (hKg t) 2)
  have hLocalW (t : ℝ) : ‖W t‖ ≤ K ^ 2 * ‖u t‖ :=
    (transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (G t) m ψ hψ).le_of_opNorm_le (hQ₀ t) (u t)
  have hWb : ∀ᵐ t ∂μ.restrict J, ‖W t‖ ≤ (1 + K ^ 2) * E := hU.mono fun t ht => by
    exact ((hLocalW t).trans (mul_le_mul_of_nonneg_left ht (sq_nonneg K))).trans (by nlinarith)
  have hZb : ∀ᵐ t ∂μ.restrict J, ‖Z t‖ ≤ (1 + K ^ 2) * E := hU.mono fun t ht => by
    exact (norm_sub_le _ _).trans ((add_le_add ht ((hLocalW t).trans
      (mul_le_mul_of_nonneg_left ht (sq_nonneg K)))).trans_eq (by ring))
  have hKernel : Continuous (fun x : ℝ × Packet => Q x.1 x.2) :=
    continuous_movingProjectedNegativeBesselAntiWick_apply ψ hψ h₃
      (X := ℝ × Packet) (A := fun x => A x.1) (D := fun x => G x.1) (z := Prod.snd)
      (fun x => hdet x.1) (hA.comp continuous_fst) (hAi.comp continuous_fst) (fun x => hL x.1)
      (fun x => hI x.1) (hG.comp continuous_fst) (hGi.comp continuous_fst) m continuous_snd
  have term (f g : ℝ → Packet) (hf : AEStronglyMeasurable f (μ.restrict J))
      (hgf : AEStronglyMeasurable g (μ.restrict J)) (hfB : ∀ᵐ t ∂μ.restrict J, ‖f t‖ ≤ (1 + K ^ 2) * E)
      (hgB : ∀ᵐ t ∂μ.restrict J, ‖g t‖ ≤ (1 + K ^ 2) * E) (b : ℝ) (hb : |b| ≤ 1) :
      let Y := J.indicator fun t => P (Q t (B t (f t) (g t)) - b • B t (f t) (g t))
      MemLp Y (4 / 3) μ ∧ (eLpNorm Y (4 / 3) μ).toReal ≤ (‖P‖ * C * E ^ 2) * (μ J).toReal ^ (3 / 4 : ℝ) := by
    intro Y
    let F (t : ℝ) := B t (f t) (g t)
    let T (t : ℝ) := P (Q t (F t) - b • F t)
    let cap := ‖P‖ * C * E ^ 2
    have hcap : 0 ≤ cap := by dsimp only [cap]; positivity
    have hF := aestronglyMeasurable_affineBesselConvectionL1 G hG hGi gInv hg f g hf hgf
    let input (t : ℝ) : ℝ × Packet := (t, F t)
    let applyMask (x : ℝ × Packet) : Packet := Q x.1 x.2
    have hTime : AEStronglyMeasurable (id : ℝ → ℝ) (μ.restrict J) := continuous_id.aestronglyMeasurable
    have hInput : AEStronglyMeasurable input (μ.restrict J) := hTime.prodMk hF
    have hQF : AEStronglyMeasurable (fun t => Q t (F t)) (μ.restrict J) := by
      have hApplied : AEStronglyMeasurable (applyMask ∘ input) (μ.restrict J) :=
        hKernel.comp_aestronglyMeasurable hInput
      simpa only [Function.comp_apply, applyMask, input] using hApplied
    let U (t : ℝ) := Q t (F t) - b • F t
    have hU' : AEStronglyMeasurable U (μ.restrict J) :=
      hQF.sub ((continuous_const_smul b).comp_aestronglyMeasurable hF)
    have hT : AEStronglyMeasurable T (μ.restrict J) := by
      have hPU : AEStronglyMeasurable (P ∘ U) (μ.restrict J) := P.continuous.comp_aestronglyMeasurable hU'
      simpa only [T, U, Function.comp_apply] using hPU
    have hY : AEStronglyMeasurable Y μ := (aestronglyMeasurable_indicator_iff hJ).2 hT
    have hTb : ∀ᵐ t ∂μ.restrict J, ‖T t‖ ≤ cap := by
      filter_upwards [hgm, hfB, hgB] with t hgt hft hgt'
      have hd : affineBesselConvectionL1Bound (G t) (gInv t) ≤ D := by
        unfold affineBesselConvectionL1Bound
        dsimp only [D]
        have hFactor : 0 ≤ 3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm) := by
          unfold inverseBesselWeightTwoNorm
          positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hKg t) hFactor) hgt (norm_nonneg _)
          (mul_nonneg hK hFactor)
      have hFt : ‖F t‖ ≤ D * (((1 + K ^ 2) * E) * ((1 + K ^ 2) * E)) :=
        (norm_affineBesselConvectionL1_le (G t) (gInv t) (f t) (g t)).trans
          (mul_le_mul hd (mul_le_mul hft hgt' (norm_nonneg _) (by positivity)) (by positivity) hD)
      calc
        _ ≤ ‖P‖ * (‖Q t (F t)‖ + ‖b • F t‖) := (P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg P))
        _ ≤ ‖P‖ * (N * ‖F t‖ + 1 * ‖F t‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (add_le_add ((Q t).le_of_opNorm_le (hQb t) _) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg P)
        _ = ‖P‖ * ((N + 1) * ‖F t‖) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFt (by positivity)) (norm_nonneg P)).trans_eq (by
          dsimp only [cap, C]
          ring)
    have hYb : ∀ᵐ t ∂μ, ‖Y t‖ ≤ J.indicator (fun _ => cap) t := by
      filter_upwards [(ae_restrict_iff' hJ).mp hTb] with t ht
      change ‖J.indicator T t‖ ≤ J.indicator (fun _ => cap) t
      by_cases htJ : t ∈ J
      · simpa only [indicator_of_mem htJ] using ht htJ
      · rw [indicator_of_notMem htJ, indicator_of_notMem htJ, norm_zero]
    have hLp : MemLp Y (4 / 3) μ := MemLp.of_bound hY cap <| hYb.mono fun t ht => by
      by_cases htJ : t ∈ J
      · simpa only [indicator_of_mem htJ] using ht
      · exact (ht.trans_eq (indicator_of_notMem htJ _)).trans hcap
    exact ⟨hLp, by simpa only [Lp.norm_toLp, cap] using norm_toLp_fourThirds_le_of_supportedCap hJ hLp hcap hYb⟩
  fin_cases i
  · simpa only [R, Matrix.cons_val_zero, one_smul] using term W W hW hW hWb hWb 1 (by norm_num)
  · simpa only [R, Matrix.cons_val_one, zero_smul, sub_zero] using term W Z hW hZ hWb hZb 0 (by norm_num)
  · simpa only [R, Matrix.cons_val_two, zero_smul, sub_zero] using term Z W hZ hW hZb hWb 0 (by norm_num)
  · simpa only [R, Matrix.cons_val_succ, Matrix.cons_val_two, zero_smul, sub_zero] using term Z Z hZ hZ hZb hZb 0 (by norm_num)

end NavierStokes
