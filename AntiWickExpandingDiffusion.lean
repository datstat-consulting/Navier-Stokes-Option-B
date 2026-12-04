import AntiWickSpatialDerivative
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Diffusion for the expanding anti-Wick mask

The position cutoff is constant near the origin and its derivative is
bounded by a constant times the inverse radius. The frequency factors
are bounded by one, including in the shrinking low-frequency strip.
The spatial commutator has an inverse-radius bound in a fixed affine frame.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "D" => LineDeriv.lineDerivOp

private theorem antiWickMaskRadius_pos (m : ℕ) : 0 < antiWickMaskRadius m :=
  pow_pos (by norm_num) _

private noncomputable def positionCutoff (R : ℝ) (y : V) : ℝ :=
  Real.smoothTransition (2 - ‖y‖ / R)

private theorem contDiff_positionCutoff {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (positionCutoff R) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : V) hR] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact Real.smoothTransition.one_of_one_le (by
      have h := (div_le_one hR).mpr hx.le
      linarith)
  · have hnorm : ContDiffAt ℝ ∞ (fun x : V => ‖x‖) y :=
      (contDiffAt_id (x := y)).norm ℝ hy
    exact Real.smoothTransition.contDiff.contDiffAt.comp y
      ((contDiffAt_const (c := (2 : ℝ))).sub (hnorm.div_const R))

private theorem hasCompactSupport_positionCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (positionCutoff R) := by
  refine HasCompactSupport.intro' (isCompact_closedBall (0 : V) (2 * R))
    Metric.isClosed_closedBall fun y hy => ?_
  have h : 2 * R < ‖y‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy
  exact Real.smoothTransition.zero_of_nonpos (by
    have hdiv := (le_div_iff₀ hR).mpr h.le
    linarith)

private theorem exists_lipschitzWith_smoothTransition :
    ∃ C : ℝ≥0, 0 < C ∧ LipschitzWith C Real.smoothTransition := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc := hs.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  let C : ℝ≥0 := ⟨max M 1, zero_le_one.trans (le_max_right _ _)⟩
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (show (1 : ℝ) ≤ C from le_max_right _ _)
  refine ⟨C, hC, lipschitzWith_of_nnnorm_deriv_le (hs.differentiable one_ne_zero) ?_⟩
  intro t
  change ‖deriv Real.smoothTransition t‖ ≤ (C : ℝ)
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM t ht).trans (le_max_left _ _)
  · have hzero : deriv Real.smoothTransition t = 0 := by
      by_cases h₀ : t < 0
      · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Iio (0 : ℝ) from h₀)] with x hx
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
        rw [he.deriv_eq, deriv_const]
      · have h₁ : 1 < t := lt_of_not_ge fun ht' => ht ⟨le_of_not_gt h₀, ht'⟩
        have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (1 : ℝ) from h₁)] with x hx
          exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
        rw [he.deriv_eq, deriv_const]
    simp only [hzero, norm_zero, NNReal.coe_nonneg]

private theorem abs_fderiv_positionCutoff_apply_le {C : ℝ≥0}
    (hC : LipschitzWith C Real.smoothTransition) {R : ℝ} (hR : 0 < R) (y d : V) :
    |fderiv ℝ (positionCutoff R) y d| ≤ (C : ℝ) / R * ‖d‖ := by
  let K : ℝ≥0 := ⟨(C : ℝ) / R, div_nonneg C.coe_nonneg hR.le⟩
  have hK : LipschitzWith K (positionCutoff R) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    calc
      _ ≤ (C : ℝ) * dist (2 - ‖x‖ / R) (2 - ‖z‖ / R) := hC.dist_le_mul _ _
      _ = (K : ℝ) * |‖x‖ - ‖z‖| := by
        rw [Real.dist_eq, show 2 - ‖x‖ / R - (2 - ‖z‖ / R) =
          -((‖x‖ - ‖z‖) / R) by ring, abs_neg, abs_div, abs_of_pos hR]
        change (C : ℝ) * (|‖x‖ - ‖z‖| / R) = (C : ℝ) / R * |‖x‖ - ‖z‖|
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x z) K.coe_nonneg
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (positionCutoff R) y).le_opNorm d).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))

private theorem expandingAntiWickMask_factor (m : ℕ) (y ξ : V) :
    expandingAntiWickMask m (y, ξ) =
      positionCutoff (antiWickMaskRadius m) y * expandingAntiWickMask m ((0 : V), ξ) := by
  classical
  by_cases hξ : ξ = 0
  · simp [expandingAntiWickMask, hξ]
  · have hzero : positionCutoff (antiWickMaskRadius m) (0 : V) = 1 :=
      Real.smoothTransition.one_of_one_le (by simp)
    simp only [expandingAntiWickMask, hξ, if_false]
    change positionCutoff (antiWickMaskRadius m) y * _ * _ =
      positionCutoff (antiWickMaskRadius m) y *
        (positionCutoff (antiWickMaskRadius m) (0 : V) * _ * _)
    rw [hzero, one_mul, mul_assoc]

/-- The expanding mask transported by the linear map on positions and
    its inverse adjoint on frequencies. -/
noncomputable def affineExpandingAntiWickMask (A : V ≃L[ℝ] V) (m : ℕ) : V × V → ℝ :=
  expandingAntiWickMask m ∘ Prod.map A A.symm.toContinuousLinearMap.adjoint

theorem measurable_affineExpandingAntiWickMask (A : V ≃L[ℝ] V) (m : ℕ) :
    Measurable (affineExpandingAntiWickMask A m) :=
  (measurable_expandingAntiWickMask m).comp
    ((A.continuous.comp continuous_fst).prodMk
      (A.symm.toContinuousLinearMap.adjoint.continuous.comp continuous_snd)).measurable

theorem abs_affineExpandingAntiWickMask_le (A : V ≃L[ℝ] V) (m : ℕ) (z : V × V) :
    |affineExpandingAntiWickMask A m z| ≤ 1 := by
  have h := expandingAntiWickMask_mem_Icc m (Prod.map A A.symm.toContinuousLinearMap.adjoint z)
  exact (abs_of_nonneg h.1).trans_le h.2

/-- Differentiation in the direction of the frame's image of the
    position vector leaves the two frequency factors intact. -/
noncomputable def affineExpandingAntiWickPositionDerivative
    (A : V ≃L[ℝ] V) (m : ℕ) (d : V) (z : V × V) : ℝ :=
  fderiv ℝ (positionCutoff (antiWickMaskRadius m)) (A z.1) (A d) *
    expandingAntiWickMask m (0, A.symm.toContinuousLinearMap.adjoint z.2)

theorem measurable_affineExpandingAntiWickPositionDerivative
    (A : V ≃L[ℝ] V) (m : ℕ) (d : V) :
    Measurable (affineExpandingAntiWickPositionDerivative A m d) := by
  have hc := (contDiff_positionCutoff (antiWickMaskRadius_pos m)).continuous_fderiv (by simp)
  unfold affineExpandingAntiWickPositionDerivative
  exact ((hc.comp (A.continuous.comp continuous_fst)).clm_apply continuous_const).measurable.mul
    ((measurable_expandingAntiWickMask m).comp
      (measurable_const.prodMk
        (A.symm.toContinuousLinearMap.adjoint.continuous.measurable.comp measurable_snd)))

theorem isWeak_affineExpandingAntiWickPositionDerivative
    (A : V ≃L[ℝ] V) (m : ℕ) (d : V) :
    IsWeakAntiWickPositionDerivative (affineExpandingAntiWickMask A m)
      (affineExpandingAntiWickPositionDerivative A m d) d := by
  intro ξ φ
  let R := antiWickMaskRadius m
  let c := expandingAntiWickMask m (0, A.symm.toContinuousLinearMap.adjoint ξ)
  let p (y : V) := positionCutoff R (A y) * c
  have hc := contDiff_positionCutoff (antiWickMaskRadius_pos m)
  have hp : ContDiff ℝ ∞ p := (hc.comp A.toContinuousLinearMap.contDiff).mul contDiff_const
  have hsupp : HasCompactSupport p :=
    ((hasCompactSupport_positionCutoff (antiWickMaskRadius_pos m)).comp_homeomorph
      A.toHomeomorph).mul_right
  let P := hsupp.toSchwartzMap hp
  have hP (x : V) : P x = affineExpandingAntiWickMask A m (x, ξ) :=
    (expandingAntiWickMask_factor m (A x) (A.symm.toContinuousLinearMap.adjoint ξ)).symm
  have hD (x : V) : D d P x = affineExpandingAntiWickPositionDerivative A m d (x, ξ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ p x d = _
    have h := ((hc.differentiable (by simp) (A x)).hasFDerivAt.comp x
      A.toContinuousLinearMap.hasFDerivAt).mul_const c
    have hd := congrArg (fun L : V →L[ℝ] ℝ => L d) h.fderiv
    change fderiv ℝ p x d = c * fderiv ℝ (positionCutoff R) (A x) (A d) at hd
    rw [hd]
    exact mul_comm _ _
  have h := SchwartzMap.integral_smul_lineDerivOp_right_eq_neg_left (μ := vol) P φ d
  simpa only [hP, hD, Complex.real_smul, neg_neg] using (congrArg Neg.neg h).symm

/-- The derivative bound is uniform in the mask index and the direction.
    The affine map enters through the image of the direction. -/
theorem exists_abs_affineExpandingAntiWickPositionDerivative_le :
    ∃ C > (0 : ℝ), ∀ (A : V ≃L[ℝ] V) (m : ℕ) (d : V) (z : V × V),
      |affineExpandingAntiWickPositionDerivative A m d z| ≤
        C / antiWickMaskRadius m * ‖A d‖ := by
  obtain ⟨C, hC, hLip⟩ := exists_lipschitzWith_smoothTransition
  refine ⟨C, hC, fun A m d z => ?_⟩
  let ξ := A.symm.toContinuousLinearMap.adjoint z.2
  have hξ := expandingAntiWickMask_mem_Icc m ((0 : V), ξ)
  unfold affineExpandingAntiWickPositionDerivative
  rw [abs_mul, abs_of_nonneg hξ.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hξ.2).trans
    (abs_fderiv_positionCutoff_apply_le hLip (antiWickMaskRadius_pos m) (A z.1) (A d))

/-- The second-order diffusion pairing for the actual transported mask
    is bounded by the inverse radius times first-order spatial norms. -/
theorem exists_affineExpandingAntiWick_diffusion_bound :
    ∃ C > (0 : ℝ), ∀ (A : V ≃L[ℝ] V) (m : ℕ) (d₁ d₂ : V) (ψ f g : 𝓢(V, ℂ))
      (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1),
      let Q := shortTimeAntiWick ψ hψ (affineExpandingAntiWickMask A m)
        (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
      ‖⟪Q (f.toLp 2 vol), (D d₂ (D d₁ g)).toLp 2 vol⟫_ℂ -
        ⟪Q ((D d₁ (D d₂ f)).toLp 2 vol), g.toLp 2 vol⟫_ℂ‖ ≤
        C / antiWickMaskRadius m * (1 + ‖A d₂‖) * ‖f.toLp 2 vol‖ * ‖(D d₁ g).toLp 2 vol‖ +
        C / antiWickMaskRadius m * (1 + ‖A d₁‖) * ‖(D d₂ f).toLp 2 vol‖ * ‖g.toLp 2 vol‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_affineExpandingAntiWickPositionDerivative_le
  refine ⟨C, hC, fun A m d₁ d₂ ψ f g hψ => ?_⟩
  have hc : 0 < C / antiWickMaskRadius m := div_pos hC (antiWickMaskRadius_pos m)
  let B (d : V) : ℝ := C / antiWickMaskRadius m * (1 + ‖A d‖)
  have hB (d : V) : 0 < B d := mul_pos hc (by positivity)
  have hb (d : V) (z : V × V) : |affineExpandingAntiWickPositionDerivative A m d z| ≤ B d :=
    (hbound A m d z).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le)
  exact shortTimeAntiWick_secondOrder_commutator_bound ψ f g hψ d₁ d₂
    (affineExpandingAntiWickMask A m) (affineExpandingAntiWickPositionDerivative A m d₁)
    (affineExpandingAntiWickPositionDerivative A m d₂) (measurable_affineExpandingAntiWickMask A m)
    (measurable_affineExpandingAntiWickPositionDerivative A m d₁)
    (measurable_affineExpandingAntiWickPositionDerivative A m d₂)
    (abs_affineExpandingAntiWickMask_le A m) (hB d₁) (hB d₂) (hb d₁) (hb d₂)
    (isWeak_affineExpandingAntiWickPositionDerivative A m d₁)
    (isWeak_affineExpandingAntiWickPositionDerivative A m d₂)

/-- The constant-coefficient affine diffusion operator on a Schwartz signal,
    in the inverse images of the orthonormal basis directions. -/
noncomputable def affineSchwartzDiffusion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : V ≃L[ℝ] V) (f : 𝓢(V, F)) : 𝓢(V, F) :=
  ∑ i : Fin 3, D (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i))
    (D (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)) f)

/-- In the metric's own affine frame, the directional factors in the
    mask derivative reduce to the norms of unit basis vectors. -/
theorem exists_affineExpandingAntiWick_metric_diffusion_bound :
    ∃ C > (0 : ℝ), ∀ (A : V ≃L[ℝ] V) (m : ℕ) (ψ f g : 𝓢(V, ℂ))
      (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1),
      let Q := shortTimeAntiWick ψ hψ (affineExpandingAntiWickMask A m)
        (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
      let d (i : Fin 3) := A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)
      ‖⟪Q (f.toLp 2 vol), (affineSchwartzDiffusion A g).toLp 2 vol⟫_ℂ -
        ⟪Q ((affineSchwartzDiffusion A f).toLp 2 vol), g.toLp 2 vol⟫_ℂ‖ ≤
        ∑ i : Fin 3, (C / antiWickMaskRadius m * ‖f.toLp 2 vol‖ * ‖(D (d i) g).toLp 2 vol‖ +
          C / antiWickMaskRadius m * ‖(D (d i) f).toLp 2 vol‖ * ‖g.toLp 2 vol‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_affineExpandingAntiWick_diffusion_bound
  refine ⟨2 * C, by positivity, fun A m ψ f g hψ => ?_⟩
  let Q := shortTimeAntiWick ψ hψ (affineExpandingAntiWickMask A m)
    (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
  let d (i : Fin 3) := A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)
  let L := SchwartzMap.toLpCLM ℂ ℂ 2 vol
  have hsum (u : 𝓢(V, ℂ)) : L (affineSchwartzDiffusion A u) =
      ∑ i : Fin 3, L (D (d i) (D (d i) u)) :=
    map_sum L _ _
  change ‖⟪Q (L f), L (affineSchwartzDiffusion A g)⟫_ℂ -
      ⟪Q (L (affineSchwartzDiffusion A f)), L g⟫_ℂ‖ ≤
    ∑ i : Fin 3, (2 * C / antiWickMaskRadius m * ‖L f‖ * ‖L (D (d i) g)‖ +
      2 * C / antiWickMaskRadius m * ‖L (D (d i) f)‖ * ‖L g‖)
  rw [hsum f, hsum g, map_sum, inner_sum, sum_inner, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hd : ‖A (d i)‖ = 1 := by
    dsimp only [d]
    rw [A.apply_symm_apply, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one]
  have hi := hbound A m (d i) (d i) ψ f g hψ
  dsimp only at hi
  rw [hd, show (1 : ℝ) + 1 = 2 by norm_num,
    show C / antiWickMaskRadius m * 2 = 2 * C / antiWickMaskRadius m by ring] at hi
  exact hi

theorem tendsto_inv_antiWickMaskRadius :
    Tendsto (fun m => (antiWickMaskRadius m)⁻¹) atTop (𝓝 0) := by
  apply Filter.Tendsto.inv_tendsto_atTop
  apply tendsto_atTop.mpr
  intro L
  filter_upwards [tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)) L]
    with m hm
  exact hm.trans (pow_le_pow_right₀ (by norm_num) (by omega))

end NavierStokes
