import AffineCutoffDerivativeBound
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)

set_option maxHeartbeats 2500000 in
/-- The three-dimensional (L^6) Sobolev estimate extends to (C^1)
    fields with square-integrable fields and derivatives. The gradient of
    the expanding cutoff tends uniformly to zero. -/
theorem memLp_six_and_eLpNorm_le_fderiv_of_contDiff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : V → F} (hu : ContDiff ℝ 1 u)
    (hu₂ : MemLp u 2 vol) (hdu₂ : MemLp (fderiv ℝ u) 2 vol) :
    MemLp u 6 vol ∧
      eLpNorm u 6 vol ≤ (SNormLESNormFDerivOfEqConst F vol 2 : ℝ≥0∞) *
        eLpNorm (fderiv ℝ u) 2 vol := by
  let χ : ContDiffBump (0 : V) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ (χ : V → ℝ) := χ.contDiff
  have hχgradc : IsCompact (tsupport (fderiv ℝ (χ : V → ℝ))) := χ.hasCompactSupport.fderiv ℝ
  obtain ⟨D₀, hD₀⟩ := hχgradc.exists_bound_of_continuousOn
    (hχ.continuous_fderiv (by simp)).continuousOn
  let D := max D₀ 0
  have hD : 0 ≤ D := le_max_right _ _
  have hχgrad (x : V) : ‖fderiv ℝ (χ : V → ℝ) x‖ ≤ D := by
    by_cases hx : x ∈ tsupport (fderiv ℝ (χ : V → ℝ))
    · exact (hD₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact hD
  let R (n : ℕ) : ℝ := (↑(n + 1) : ℝ)
  have hR (n : ℕ) : 0 < R n := by
    dsimp only [R]
    exact_mod_cast Nat.succ_pos n
  have hRinf : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let a (n : ℕ) : ℝ := (R n)⁻¹
  have ha (n : ℕ) : 0 < a n := inv_pos.mpr (hR n)
  let L (n : ℕ) : V →L[ℝ] V := a n • ContinuousLinearMap.id ℝ V
  let η (n : ℕ) : V → ℝ := χ ∘ L n
  let v (n : ℕ) (x : V) : F := η n x • u x
  have hη (n : ℕ) : ContDiff ℝ ∞ (η n) := hχ.comp (L n).contDiff
  have hv (n : ℕ) : ContDiff ℝ 1 (v n) := ((hη n).of_le (by simp)).smul hu
  have hηc (n : ℕ) : HasCompactSupport (η n) := by
    let e : V ≃L[ℝ] V := (Units.mk0 (a n) (ha n).ne') • ContinuousLinearEquiv.refl ℝ V
    have he (x : V) : e x = L n x := by
      simp only [e, L, ContinuousLinearEquiv.smul_apply, ContinuousLinearEquiv.refl_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Units.val_mk0]
    have hfun : η n = (χ : V → ℝ) ∘ e.toHomeomorph := by
      funext x
      change χ (L n x) = χ (e x)
      rw [he]
    rw [hfun]
    exact χ.hasCompactSupport.comp_homeomorph e.toHomeomorph
  have hvcomp (n : ℕ) : HasCompactSupport (v n) := (hηc n).smul_right
  have hηgrad (n : ℕ) (x : V) : ‖fderiv ℝ (η n) x‖ ≤ D * a n := by
    have he := ((hχ.differentiable (by simp)) (L n x)).hasFDerivAt.comp x (L n).hasFDerivAt
    change ‖fderiv ℝ ((χ : V → ℝ) ∘ L n) x‖ ≤ _
    rw [he.fderiv]
    have hL : ‖L n‖ = a n := by
      dsimp only [L]
      rw [norm_smul, Real.norm_of_nonneg (ha n).le, ContinuousLinearMap.norm_id, mul_one]
    rw [← hL]
    exact ((fderiv ℝ (χ : V → ℝ) (L n x)).opNorm_comp_le (L n)).trans
      (mul_le_mul_of_nonneg_right (hχgrad _) (norm_nonneg _))
  let M (n : ℕ) : V → ℝ := (fun x => ‖fderiv ℝ u x‖) + (D * a n) • fun x => ‖u x‖
  have hpoint (n : ℕ) (x : V) : ‖fderiv ℝ (v n) x‖ ≤ ‖M n x‖ := by
    have hη₁ : ‖η n x‖ ≤ 1 := by
      change ‖χ (L n x)‖ ≤ 1
      rw [Real.norm_of_nonneg χ.nonneg]
      exact χ.le_one
    have hM : M n x = ‖fderiv ℝ u x‖ + (D * a n) * ‖u x‖ := rfl
    rw [hM, Real.norm_of_nonneg (by positivity)]
    exact (norm_fderiv_real_smul_le ((hη n).differentiable (by simp) x)
      (hu.differentiable (by simp) x)).trans
      (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hη₁)
        (mul_le_mul_of_nonneg_right (hηgrad n x) (norm_nonneg _)))
  have hgrad (n : ℕ) : eLpNorm (fderiv ℝ (v n)) 2 vol ≤
      eLpNorm (fderiv ℝ u) 2 vol + ENNReal.ofReal (D * a n) * eLpNorm u 2 vol := by
    refine (eLpNorm_mono_ae (Eventually.of_forall (hpoint n))).trans ?_
    have henorm : ‖D * a n‖ₑ = ENNReal.ofReal (D * a n) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    simpa only [M, eLpNorm_const_smul, eLpNorm_norm, henorm] using
      eLpNorm_add_le hdu₂.norm.aestronglyMeasurable
        (hu₂.norm.aestronglyMeasurable.const_smul (D * a n)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let K : ℝ≥0∞ := SNormLESNormFDerivOfEqConst F vol 2
  have hK : K ≠ (∞ : ℝ≥0∞) := ENNReal.coe_ne_top
  let B (n : ℕ) := K *
    (eLpNorm (fderiv ℝ u) 2 vol + ENNReal.ofReal (D * a n) * eLpNorm u 2 vol)
  have hsmall (n : ℕ) : eLpNorm (v n) 6 vol ≤ B n := by
    have hSob := eLpNorm_le_eLpNorm_fderiv_of_eq vol (hv n) (hvcomp n)
      (p := 2) (p' := 6) (by norm_num) (by norm_num [finrank_euclideanSpace])
      (by norm_num [finrank_euclideanSpace])
    exact hSob.trans (mul_le_mul_left' (hgrad n) K)
  have hvanish : Tendsto (fun n => ENNReal.ofReal (D * a n)) atTop (𝓝 0) := by
    have hinv : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRinf
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hinv.const_mul D)
  have hErr : Tendsto (fun n => ENNReal.ofReal (D * a n) * eLpNorm u 2 vol) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hvanish (Or.inr hu₂.eLpNorm_lt_top.ne)
  have hB : Tendsto B atTop (𝓝 (K * eLpNorm (fderiv ℝ u) 2 vol)) := by
    have ht := (tendsto_const_nhds (x := eLpNorm (fderiv ℝ u) 2 vol)).add hErr
    simpa only [B, add_zero] using ENNReal.Tendsto.const_mul (a := K) ht (Or.inr hK)
  have hvl : ∀ᵐ x ∂vol, Tendsto (fun n => v n x) atTop (𝓝 (u x)) := by
    refine Eventually.of_forall fun x => ?_
    have heq : (fun n => v n x) =ᶠ[atTop] fun _ => u x := by
      filter_upwards [(tendsto_atTop.mp hRinf) ‖x‖] with n hn
      change χ (L n x) • u x = u x
      have hone : χ (L n x) = 1 := by
        apply χ.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖(R n)⁻¹ • x‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (ha n).le, ← div_eq_inv_mul]
        exact (div_le_one (hR n)).mpr hn
      rw [hone, one_smul]
    exact tendsto_const_nhds.congr' heq.symm
  have hu₆ : eLpNorm u 6 vol ≤ K * eLpNorm (fderiv ℝ u) 2 vol :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hv n).continuous.aestronglyMeasurable) u hvl).trans
      ((liminf_le_liminf (Eventually.of_forall hsmall)).trans_eq hB.liminf_eq)
  refine ⟨⟨hu.continuous.aestronglyMeasurable, hu₆.trans_lt ?_⟩, hu₆⟩
  exact (ENNReal.mul_ne_top hK hdu₂.eLpNorm_lt_top.ne).lt_top

end NavierStokes
