import ShortTimeFourier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Anti-Wick localization by a measurable mask

The operator is the phase analysis, multiplication by a real mask, and
the adjoint phase analysis. The results apply to the short-time Fourier
isometry and to any other isometric phase analysis.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

section Multiplier

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem memLp_realL2Mul {a : X → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1)
    (f : Lp ℂ 2 μ) : MemLp (fun x => (a x : ℂ) * f x) 2 μ := by
  have hm := (Complex.continuous_ofReal.measurable.comp ha).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).mono hm (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

noncomputable def realL2Multiplier (a : X → ℝ) (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (memLp_realL2Mul ha hb f).toLp (fun x => (a x : ℂ) * f x)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(memLp_realL2Mul ha hb (f + g)).coeFn_toLp,
          (memLp_realL2Mul ha hb f).coeFn_toLp, (memLp_realL2Mul ha hb g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add
            ((memLp_realL2Mul ha hb f).toLp (fun x => (a x : ℂ) * f x))
            ((memLp_realL2Mul ha hb g).toLp (fun x => (a x : ℂ) * g x))] with x hfg hf hg ha₁ ha₂
        rw [hfg, ha₂]
        change (a x : ℂ) * (f + g) x =
          ((memLp_realL2Mul ha hb f).toLp (fun x => (a x : ℂ) * f x)) x +
          ((memLp_realL2Mul ha hb g).toLp (fun x => (a x : ℂ) * g x)) x
        rw [hf, hg, ha₁]
        exact mul_add ..
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(memLp_realL2Mul ha hb (c • f)).coeFn_toLp,
          (memLp_realL2Mul ha hb f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_realL2Mul ha hb f).toLp (fun x => (a x : ℂ) * f x))] with x hcf hf hs₁ hs₂
        simp only [RingHom.id_apply]
        rw [hcf, hs₂]
        change (a x : ℂ) * (c • f) x = c * ((memLp_realL2Mul ha hb f).toLp (fun x => (a x : ℂ) * f x)) x
        rw [hf, hs₁]
        change (a x : ℂ) * (c * f x) = c * ((a x : ℂ) * f x)
        exact mul_left_comm .. }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(memLp_realL2Mul ha hb f).coeFn_toLp] with x hx
  change ‖((memLp_realL2Mul ha hb f).toLp (fun x => (a x : ℂ) * f x)) x‖ ≤ ‖f x‖
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

theorem coeFn_realL2Multiplier {a : X → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1)
    (f : Lp ℂ 2 μ) : (realL2Multiplier a ha hb f : X → ℂ) =ᶠ[ae μ] fun x => (a x : ℂ) * f x :=
  (memLp_realL2Mul ha hb f).coeFn_toLp

private theorem realL2Multiplier_pullback {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {κ : Y → X} (hκ : MeasurePreserving κ ν μ) {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) (f : Lp ℂ 2 μ) :
    realL2Multiplier (a ∘ κ) (ha.comp hκ.measurable) (fun y => hb (κ y)) (Lp.compMeasurePreserving κ hκ f) =
      Lp.compMeasurePreserving κ hκ (realL2Multiplier a ha hb f) := by
  apply Lp.ext
  filter_upwards [coeFn_realL2Multiplier (ha.comp hκ.measurable) (fun y => hb (κ y)) (Lp.compMeasurePreserving κ hκ f),
    Lp.coeFn_compMeasurePreserving f hκ, Lp.coeFn_compMeasurePreserving (realL2Multiplier a ha hb f) hκ,
    (coeFn_realL2Multiplier ha hb f).comp_tendsto hκ.quasiMeasurePreserving.tendsto_ae] with y h1 h2 h3 h4
  rw [h1, h3]
  change (a (κ y) : ℂ) * (Lp.compMeasurePreserving κ hκ f) y = realL2Multiplier a ha hb f (κ y)
  rw [h2]
  exact h4.symm

theorem norm_realL2Multiplier_apply_le {a : X → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1)
    (f : Lp ℂ 2 μ) : ‖realL2Multiplier a ha hb f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_realL2Multiplier ha hb f] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

private theorem norm_sq_toL2 (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    _ = Complex.reCLM ⟪f, f⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖f‖ ^ 2 = Complex.reCLM (((‖f‖ : ℝ) : ℂ) ^ 2)
      rw [← Complex.ofReal_pow]
      rfl
    _ = ∫ x, Complex.reCLM ⟪f x, f x⟫_ℂ ∂μ := by
      rw [L2.inner_def]
      exact (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
      change Complex.reCLM ⟪f x, f x⟫_ℂ = ‖f x‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K]
      change Complex.reCLM (((‖f x‖ : ℝ) : ℂ) ^ 2) = ‖f x‖ ^ 2
      rw [← Complex.ofReal_pow]
      rfl)

private theorem re_inner_real_mul (r : ℝ) (w : ℂ) :
    Complex.reCLM ⟪(r : ℂ) * w, w⟫_ℂ = r * ‖w‖ ^ 2 := by
  rw [RCLike.inner_apply', map_mul (starRingEnd ℂ), Complex.conj_ofReal, mul_assoc, ← RCLike.inner_apply',
    inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]

private theorem realL2Multiplier_quadratic (a : X → ℝ) (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1)
    (f : Lp ℂ 2 μ) : Integrable (fun x => a x * ‖f x‖ ^ 2) μ ∧
      (⟪realL2Multiplier a ha hb f, f⟫_ℂ).re = ∫ x, a x * ‖f x‖ ^ 2 ∂μ := by
  let M := realL2Multiplier a ha hb f
  have hi := L2.integrable_inner (𝕜 := ℂ) M f
  have he : (fun x => Complex.reCLM ⟪M x, f x⟫_ℂ) =ᶠ[ae μ] fun x => a x * ‖f x‖ ^ 2 := by
    filter_upwards [coeFn_realL2Multiplier ha hb f] with x hx
    rw [show M x = _ from hx, re_inner_real_mul]
  refine ⟨(Complex.reCLM.integrable_comp hi).congr he, ?_⟩
  change Complex.reCLM ⟪M, f⟫_ℂ = _
  rw [L2.inner_def]
  exact (Complex.reCLM.integral_comp_comm hi).symm.trans (integral_congr_ae he)

private theorem realL2Multiplier_symmetric (a : X → ℝ) (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1)
    (f g : Lp ℂ 2 μ) :
    ⟪realL2Multiplier a ha hb f, g⟫_ℂ = ⟪f, realL2Multiplier a ha hb g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_realL2Multiplier ha hb f, coeFn_realL2Multiplier ha hb g] with z hf hg
  change ⟪realL2Multiplier a ha hb f z, g z⟫_ℂ = ⟪f z, realL2Multiplier a ha hb g z⟫_ℂ
  rw [hf, hg, RCLike.inner_apply', RCLike.inner_apply', map_mul (starRingEnd ℂ), Complex.conj_ofReal]
  ring

theorem realL2Multiplier_adjoint_eq (a : X → ℝ) (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    (realL2Multiplier (μ := μ) a ha hb).adjoint = realL2Multiplier a ha hb :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr (realL2Multiplier_symmetric a ha hb)).symm

/-- A real multiplier with an arbitrary uniform positive bound. -/
noncomputable def boundedRealL2Multiplier (a : X → ℝ) (ha : Measurable a) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x, |a x| ≤ K) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (K : ℂ) • realL2Multiplier (fun x => a x / K) (ha.div_const K) (fun x => by
    rw [abs_div, abs_of_pos hK]
    exact (div_le_one₀ hK).mpr (hb x))

theorem coeFn_boundedRealL2Multiplier (a : X → ℝ) (ha : Measurable a) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x, |a x| ≤ K) (f : Lp ℂ 2 μ) :
    (boundedRealL2Multiplier a ha hK hb f : X → ℂ) =ᶠ[ae μ] fun x => (a x : ℂ) * f x := by
  have hb₁ (x : X) : |a x / K| ≤ 1 := by
    rw [abs_div, abs_of_pos hK]
    exact (div_le_one₀ hK).mpr (hb x)
  let M := realL2Multiplier (μ := μ) (fun x => a x / K) (ha.div_const K) hb₁
  change ((K : ℂ) • M f : Lp ℂ 2 μ) =ᶠ[ae μ] _
  filter_upwards [Lp.coeFn_smul (K : ℂ) (M f), coeFn_realL2Multiplier (ha.div_const K) hb₁ f] with x h₁ h₂
  rw [h₁]
  change (K : ℂ) * M f x = _
  rw [show M f x = _ from h₂, Complex.ofReal_div]
  field_simp [show (K : ℂ) ≠ 0 by exact_mod_cast hK.ne']

theorem norm_boundedRealL2Multiplier_le (a : X → ℝ) (ha : Measurable a) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x, |a x| ≤ K) : ‖boundedRealL2Multiplier (μ := μ) a ha hK hb‖ ≤ K := by
  rw [boundedRealL2Multiplier, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
  refine mul_le_of_le_one_right hK.le ?_
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact norm_realL2Multiplier_apply_le _ _ f

theorem boundedRealL2Multiplier_adjoint_eq (a : X → ℝ) (ha : Measurable a) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x, |a x| ≤ K) :
    (boundedRealL2Multiplier (μ := μ) a ha hK hb).adjoint = boundedRealL2Multiplier a ha hK hb := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  simp only [boundedRealL2Multiplier, ContinuousLinearMap.smul_apply]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, realL2Multiplier_symmetric]

theorem boundedRealL2Multiplier_one (a : X → ℝ) (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) :
    boundedRealL2Multiplier (μ := μ) a ha zero_lt_one hb = realL2Multiplier a ha hb := by
  ext f : 1
  apply Lp.ext
  filter_upwards [coeFn_boundedRealL2Multiplier a ha zero_lt_one hb f, coeFn_realL2Multiplier ha hb f] with x h₁ h₂
  exact h₁.trans h₂.symm

/-- Uniform differentiation of the symbol differentiates the multiplier in
    operator norm, including for signed derivatives of a positive mask. -/
theorem hasDerivAt_boundedRealL2Multiplier [IsScalarTower ℝ ℂ (Lp ℂ 2 μ)]
    {τ K K' : ℝ} {a : ℝ → X → ℝ} {a' : X → ℝ} (hK : 0 < K) (hK' : 0 < K')
    (ha : ∀ t, Measurable (a t)) (ha' : Measurable a') (hb : ∀ t x, |a t x| ≤ K) (hb' : ∀ x, |a' x| ≤ K')
    (hTaylor : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ x, |a t x - a τ x - (t - τ) * a' x| ≤ ε * |t - τ|) :
    HasDerivAt (fun t => (boundedRealL2Multiplier (μ := μ) (a t) (ha t) hK (hb t)).restrictScalars ℝ)
      ((boundedRealL2Multiplier (μ := μ) a' ha' hK' hb').restrictScalars ℝ) τ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hTaylor ε hε] with t ht
  let A (s : ℝ) := boundedRealL2Multiplier (μ := μ) (a s) (ha s) hK (hb s)
  let A' := boundedRealL2Multiplier (μ := μ) a' ha' hK' hb'
  let δ := ε * |t - τ|
  have hδ : 0 ≤ δ := mul_nonneg hε.le (abs_nonneg _)
  change ‖(A t).restrictScalars ℝ - (A τ).restrictScalars ℝ - (t - τ) • A'.restrictScalars ℝ‖ ≤ δ
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro f
  change ‖A t f - A τ f - (t - τ) • A' f‖ ≤ δ * ‖f‖
  have hc : ‖((δ : ℂ) • f)‖ = δ * ‖f‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
  rw [← hc]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_boundedRealL2Multiplier _ (ha t) hK (hb t) f,
    coeFn_boundedRealL2Multiplier _ (ha τ) hK (hb τ) f,
    coeFn_boundedRealL2Multiplier _ ha' hK' hb' f,
    Lp.coeFn_sub (A t f) (A τ f), Lp.coeFn_smul (t - τ) (A' f),
    Lp.coeFn_sub (A t f - A τ f) ((t - τ) • A' f), Lp.coeFn_smul (δ : ℂ) f] with x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇
  rw [hx₆]
  change ‖(A t f - A τ f) x - ((t - τ) • A' f : Lp ℂ 2 μ) x‖ ≤ ‖((δ : ℂ) • f : Lp ℂ 2 μ) x‖
  rw [hx₄, hx₅, hx₇]
  change ‖A t f x - A τ f x - (t - τ) • A' f x‖ ≤ ‖(δ : ℂ) * f x‖
  rw [hx₁, hx₂, hx₃, Complex.real_smul]
  have he : (a t x : ℂ) * f x - (a τ x : ℂ) * f x - (↑(t - τ) : ℂ) * ((a' x : ℂ) * f x) =
      ((a t x - a τ x - (t - τ) * a' x : ℝ) : ℂ) * f x := by push_cast; ring
  rw [he, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_right (ht x) (norm_nonneg _)

theorem hasDerivAt_realL2Multiplier_adjoint [IsScalarTower ℝ ℂ (Lp ℂ 2 μ)]
    {τ K' : ℝ} {a : ℝ → X → ℝ} {a' : X → ℝ} (hK' : 0 < K')
    (ha : ∀ t, Measurable (a t)) (ha' : Measurable a') (hb : ∀ t x, |a t x| ≤ 1) (hb' : ∀ x, |a' x| ≤ K')
    (hTaylor : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ x, |a t x - a τ x - (t - τ) * a' x| ≤ ε * |t - τ|) :
    HasDerivAt (fun t => (realL2Multiplier (μ := μ) (a t) (ha t) (hb t)).adjoint.restrictScalars ℝ)
      ((boundedRealL2Multiplier (μ := μ) a' ha' hK' hb').adjoint.restrictScalars ℝ) τ := by
  simp only [realL2Multiplier_adjoint_eq, boundedRealL2Multiplier_adjoint_eq]
  simpa only [boundedRealL2Multiplier_one] using
    hasDerivAt_boundedRealL2Multiplier (μ := μ) zero_lt_one hK' ha ha' hb hb' hTaylor

end Multiplier

section Localization

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace X] {μ : Measure X}

noncomputable def antiWick (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (a : X → ℝ) (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) : H →L[ℂ] H :=
  V.toContinuousLinearMap.adjoint.comp ((realL2Multiplier a ha hb).comp V.toContinuousLinearMap)

private theorem norm_adjoint_analysis_le (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (g : Lp ℂ 2 μ) :
    ‖V.toContinuousLinearMap.adjoint g‖ ≤ ‖g‖ := by
  calc
    _ ≤ ‖V.toContinuousLinearMap.adjoint‖ * ‖g‖ := (V.toContinuousLinearMap.adjoint).le_opNorm g
    _ ≤ ‖g‖ := by
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [ContinuousLinearMap.adjoint.norm_map]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro f
      simp

theorem norm_antiWick_apply_le (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) (f : H) : ‖antiWick V a ha hb f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ‖realL2Multiplier a ha hb (V f)‖ := norm_adjoint_analysis_le V _
    _ ≤ ‖V f‖ := norm_realL2Multiplier_apply_le ha hb (V f)
    _ = _ := V.norm_map f

theorem norm_antiWick_le_one (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) : ‖antiWick V a ha hb‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa only [one_mul] using norm_antiWick_apply_le V ha hb f

theorem antiWick_quadratic (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) (f : H) :
    (⟪antiWick V a ha hb f, f⟫_ℂ).re = ∫ x, a x * ‖V f x‖ ^ 2 ∂μ := by
  simp only [antiWick, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  exact (realL2Multiplier_quadratic a ha hb (V f)).2

theorem antiWick_adjoint_eq (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) : (antiWick V a ha hb).adjoint = antiWick V a ha hb := by
  ext1 f
  apply ext_inner_right ℂ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [antiWick, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  exact (realL2Multiplier_symmetric a ha hb (V f) (V h)).symm

theorem antiWick_quadratic_lintegral (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) (hpos : ∀ x, 0 ≤ a x) (f : H) :
    ENNReal.ofReal (⟪antiWick V a ha hb f, f⟫_ℂ).re =
      ∫⁻ x, ENNReal.ofReal (a x) * ‖V f x‖ₑ ^ (2 : ℕ) ∂μ := by
  rw [antiWick_quadratic,
    ofReal_integral_eq_lintegral_ofReal (realL2Multiplier_quadratic a ha hb (V f)).1
      (Eventually.of_forall fun x => mul_nonneg (hpos x) (sq_nonneg _))]
  exact lintegral_congr fun x => by
    rw [ENNReal.ofReal_mul (hpos x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem antiWick_quadratic_nonneg (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) (hpos : ∀ x, 0 ≤ a x) (f : H) :
    0 ≤ (⟪antiWick V a ha hb f, f⟫_ℂ).re := by
  rw [antiWick_quadratic]
  exact integral_nonneg fun x => mul_nonneg (hpos x) (sq_nonneg _)

theorem antiWick_quadratic_mono (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a b : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (ha₁ : ∀ x, |a x| ≤ 1) (hb₁ : ∀ x, |b x| ≤ 1)
    (hle : ∀ x, a x ≤ b x) (f : H) :
    (⟪antiWick V a ha ha₁ f, f⟫_ℂ).re ≤ (⟪antiWick V b hb hb₁ f, f⟫_ℂ).re := by
  rw [antiWick_quadratic, antiWick_quadratic]
  exact integral_mono (realL2Multiplier_quadratic a ha ha₁ (V f)).1
    (realL2Multiplier_quadratic b hb hb₁ (V f)).1 fun x => mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)

theorem antiWick_one (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) :
    antiWick V (fun _ => 1) measurable_const (fun _ => by norm_num) = 1 := by
  have he : realL2Multiplier (μ := μ) (fun _ => 1) measurable_const (fun _ => by norm_num) = 1 := by
    apply ContinuousLinearMap.ext
    intro g
    apply Lp.ext
    filter_upwards [coeFn_realL2Multiplier (a := fun _ => 1) measurable_const (fun _ => by norm_num) g] with x hx
    simpa using hx
  unfold antiWick
  rw [he]
  exact V.adjoint_comp_self

theorem norm_sq_antiWick_sub_apply_le (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a b : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (ha₁ : ∀ x, |a x| ≤ 1) (hb₁ : ∀ x, |b x| ≤ 1)
    (f : H) : ‖antiWick V b hb hb₁ f - antiWick V a ha ha₁ f‖ ^ 2 ≤
      ∫ x, (b x - a x) ^ 2 * ‖V f x‖ ^ 2 ∂μ := by
  let p := realL2Multiplier b hb hb₁ (V f)
  let q := realL2Multiplier a ha ha₁ (V f)
  have hx : (fun x => ‖(p - q) x‖ ^ 2) =ᶠ[ae μ] fun x => (b x - a x) ^ 2 * ‖V f x‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub p q, coeFn_realL2Multiplier hb hb₁ (V f),
      coeFn_realL2Multiplier ha ha₁ (V f)] with x hs hp hq
    have hw : (p - q) x = ((b x - a x : ℝ) : ℂ) * V f x := by
      rw [hs]
      change p x - q x = _
      rw [show p x = _ from hp, show q x = _ from hq, ← sub_mul, Complex.ofReal_sub]
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    _ = ‖V.toContinuousLinearMap.adjoint (p - q)‖ ^ 2 := by simp [antiWick, p, q]
    _ ≤ ‖p - q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_analysis_le V _) _
    _ = _ := (norm_sq_toL2 (p - q)).trans (integral_congr_ae hx)

theorem norm_sq_realL2Multiplier_le_maskMass {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) (hpos : ∀ x, 0 ≤ a x) (f : Lp ℂ 2 μ) :
    ‖realL2Multiplier a ha hb f‖ ^ 2 ≤ ∫ z, a z * ‖f z‖ ^ 2 ∂μ := by
  let F := realL2Multiplier a ha hb f
  have hF : Integrable (fun z => ‖F z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hpt : ∀ᵐ z ∂μ, ‖F z‖ ^ 2 ≤ a z * ‖f z‖ ^ 2 := by
    filter_upwards [coeFn_realL2Multiplier ha hb f] with z hz
    rw [show F z = _ from hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos z), mul_pow]
    have hle : a z ≤ 1 := (le_abs_self _).trans (hb z)
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg (hpos z) (sub_nonneg.mpr hle)]) (sq_nonneg _)
  exact (norm_sq_toL2 F).trans_le (integral_mono_ae hF (realL2Multiplier_quadratic a ha hb f).1 hpt)

theorem norm_sq_antiWick_le_quadratic (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) (hpos : ∀ x, 0 ≤ a x) (f : H) :
    ‖antiWick V a ha hb f‖ ^ 2 ≤ (⟪antiWick V a ha hb f, f⟫_ℂ).re := by
  calc
    _ ≤ ‖realL2Multiplier a ha hb (V f)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_analysis_le V _) _
    _ ≤ ∫ z, a z * ‖V f z‖ ^ 2 ∂μ := norm_sq_realL2Multiplier_le_maskMass ha hb hpos (V f)
    _ = _ := (antiWick_quadratic V ha hb f).symm

/-- The terminal comparison uses the adjoint to transfer an error in retaining
    a test operator into the localized norm of the signal. -/
theorem norm_retained_test_le (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a)
    (hb : ∀ x, |a x| ≤ 1) (hpos : ∀ x, 0 ≤ a x) (T : H →L[ℂ] H)
    (hT : T.adjoint = T) (hTnorm : ‖T‖ ≤ 1) {ε : ℝ}
    (hretain : ‖((1 : H →L[ℂ] H) - antiWick V a ha hb).comp T‖ ≤ ε) (f : H) :
    ‖T f‖ ≤ Real.sqrt (⟪antiWick V a ha hb f, f⟫_ℂ).re + ε * ‖f‖ := by
  let Q := antiWick V a ha hb
  let D := (1 : H →L[ℂ] H) - Q
  have hDQ : D.adjoint = D := by
    change ((1 : H →L[ℂ] H) - Q).adjoint = _
    rw [map_sub, antiWick_adjoint_eq]
    rw [show ((1 : H →L[ℂ] H)).adjoint = 1 from ContinuousLinearMap.adjoint_id]
  have hTd : ‖T.comp D‖ ≤ ε := by
    rw [← ContinuousLinearMap.adjoint.norm_map (T.comp D), ContinuousLinearMap.adjoint_comp, hT, hDQ]
    exact hretain
  have hsum : T (Q f) + T (D f) = T f := by
    rw [← map_add]
    congr 1
    change Q f + (f - Q f) = f
    abel
  have hQ : ‖Q f‖ ≤ Real.sqrt (⟪Q f, f⟫_ℂ).re :=
    (Real.le_sqrt (norm_nonneg _) (antiWick_quadratic_nonneg V ha hb hpos f)).mpr
      (norm_sq_antiWick_le_quadratic V ha hb hpos f)
  calc
    _ = ‖T (Q f) + T (D f)‖ := congrArg norm hsum.symm
    _ ≤ ‖T (Q f)‖ + ‖T (D f)‖ := norm_add_le _ _
    _ ≤ ‖Q f‖ + ε * ‖f‖ := add_le_add
      ((T.le_opNorm (Q f)).trans (mul_le_of_le_one_left (norm_nonneg _) hTnorm))
      (((T.comp D).le_opNorm f).trans (mul_le_mul_of_nonneg_right hTd (norm_nonneg _)))
    _ ≤ _ := add_le_add hQ le_rfl

/-- Retention on a core requires a mask deficit bound there and a bound for
    the frame leakage outside it. The estimate is independent of the number
    of collars in the core. -/
theorem norm_antiWick_compl_comp_le_of_core_tail (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ}
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) (ha₀ : ∀ x, 0 ≤ a x)
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) {core : Set X} (hcore : MeasurableSet core)
    {δ σ : ℝ} (hmask : ∀ x ∈ core, 1 - a x ≤ δ)
    (hleak : ∀ f : H, (∫ x in coreᶜ, ‖V (T f) x‖ ^ 2 ∂μ) ≤ σ ^ 2 * ‖f‖ ^ 2) :
    ‖((1 : H →L[ℂ] H) - antiWick V a ha hb).comp T‖ ≤ Real.sqrt (δ ^ 2 + σ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  let U := V (T f)
  let F (x : X) := ‖U x‖ ^ 2
  let W (x : X) := (1 - a x) ^ 2 * F x
  have hF : Integrable F μ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hle (x : X) : 0 ≤ 1 - a x ∧ 1 - a x ≤ 1 :=
    ⟨sub_nonneg.mpr ((le_abs_self _).trans (hb x)), sub_le_self _ (ha₀ x)⟩
  have hW : Integrable W μ :=
    (realL2Multiplier_quadratic (fun x => (1 - a x) ^ 2) ((measurable_const.sub ha).pow_const 2)
      (fun x => by simpa [abs_of_nonneg (sq_nonneg (1 - a x))] using
        pow_le_pow_left₀ (hle x).1 (hle x).2 2) U).1
  have hWcore : (∫ x in core, W x ∂μ) ≤ δ ^ 2 * ‖T f‖ ^ 2 := by
    calc
      _ ≤ ∫ x in core, δ ^ 2 * F x ∂μ :=
        setIntegral_mono_on hW.integrableOn (hF.const_mul _).integrableOn hcore fun x hx =>
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hle x).1 (hmask x hx) 2) (sq_nonneg _)
      _ = δ ^ 2 * ∫ x in core, F x ∂μ := integral_const_mul _ _
      _ ≤ δ ^ 2 * ∫ x, F x ∂μ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [← integral_add_compl hcore hF]
        exact le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg _)
      _ = _ := by rw [show (∫ x, F x ∂μ) = ‖U‖ ^ 2 from (norm_sq_toL2 U).symm, V.norm_map]
  have hWtail : (∫ x in coreᶜ, W x ∂μ) ≤ σ ^ 2 * ‖f‖ ^ 2 := by
    refine (setIntegral_mono_on hW.integrableOn hF.integrableOn hcore.compl fun x _ => ?_).trans (hleak f)
    have hsq : (1 - a x) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (hle x).1 (hle x).2 2
    exact mul_le_of_le_one_left (sq_nonneg _) hsq
  have hn : ‖T f‖ ≤ ‖f‖ := (T.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  have hd := norm_sq_antiWick_sub_apply_le V ha (b := fun _ => 1) measurable_const hb
    (fun _ => by norm_num) (T f)
  rw [antiWick_one] at hd
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∫ x, W x ∂μ := hd
    _ = (∫ x in core, W x ∂μ) + ∫ x in coreᶜ, W x ∂μ := (integral_add_compl hcore hW).symm
    _ ≤ δ ^ 2 * ‖f‖ ^ 2 + σ ^ 2 * ‖f‖ ^ 2 :=
      add_le_add (hWcore.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _))) hWtail
    _ = _ := (add_mul ..).symm

/-- The squared mask deficit tends to zero when the masks exhaust the
    support of the coefficient field. -/
theorem tendsto_integral_sq_mask_deficit (g : Lp ℂ 2 μ) (a : ℕ → X → ℝ)
    (ha : ∀ n, Measurable (a n)) (ha₀ : ∀ n x, 0 ≤ a n x) (ha₁ : ∀ n x, a n x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, g x = 0 ∨ Tendsto (fun n => a n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, (1 - a n x) ^ 2 * ‖g x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let d (n : ℕ) (x : X) := (1 - a n x) ^ 2 * ‖g x‖ ^ 2
  have hg : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have h := tendsto_integral_of_dominated_convergence (F := d) (f := fun _ => (0 : ℝ))
    (fun x => ‖g x‖ ^ 2)
    (fun n => ((measurable_const.sub (ha n)).pow_const 2).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    hg (fun n => Eventually.of_forall fun x => ?_) ?_
  · simpa [d] using h
  · change ‖(1 - a n x) ^ 2 * ‖g x‖ ^ 2‖ ≤ ‖g x‖ ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr (ha₁ n x)) (sub_le_self _ (ha₀ n x)) 2
  · filter_upwards [hlim] with x hx
    rcases hx with hx | hx
    · simp [d, hx]
    · simpa [d] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hx |>.pow 2 |>.mul_const (‖g x‖ ^ 2))

/-- An exhausting sequence of masks gives strong convergence to the identity. -/
theorem tendsto_antiWick_apply_of_mask_tendsto_one (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (a : ℕ → X → ℝ)
    (ha : ∀ n, Measurable (a n)) (ha₀ : ∀ n x, 0 ≤ a n x) (ha₁ : ∀ n x, a n x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 1)) (f : H) :
    Tendsto (fun n => antiWick V (a n) (ha n) (fun x => abs_le.mpr ⟨by linarith [ha₀ n x], ha₁ n x⟩) f)
      atTop (𝓝 f) := by
  let g := V f
  let d (n : ℕ) (x : X) := (1 - a n x) ^ 2 * ‖g x‖ ^ 2
  have hdlim : Tendsto (fun n => ∫ x, d n x ∂μ) atTop (𝓝 0) := by
    exact tendsto_integral_sq_mask_deficit g a ha ha₀ ha₁ (hlim.mono fun _ h => Or.inr h)
  have hd (n : ℕ) :
      ‖antiWick V (a n) (ha n) (fun x => abs_le.mpr ⟨by linarith [ha₀ n x], ha₁ n x⟩) f - f‖ ^ 2 ≤
        ∫ x, d n x ∂μ := by
    rw [norm_sub_rev]
    have h := norm_sq_antiWick_sub_apply_le V (b := fun _ => 1) (ha n) measurable_const
      (fun x => abs_le.mpr ⟨by linarith [ha₀ n x], ha₁ n x⟩) (fun _ => by norm_num) f
    simpa only [antiWick_one, ContinuousLinearMap.one_apply] using h
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdlim (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero] at h
  have hb := (hd n).trans_lt ((le_abs_self _).trans_lt h)
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (antiWick V (a n) (ha n) (fun x => abs_le.mpr ⟨by linarith [ha₀ n x], ha₁ n x⟩) f - f)]

/-- The same exhaustion is uniform over a compact set of snapshots. -/
theorem tendstoUniformlyOn_antiWick_of_mask_tendsto_one (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (a : ℕ → X → ℝ)
    (ha : ∀ n, Measurable (a n)) (ha₀ : ∀ n x, 0 ≤ a n x) (ha₁ : ∀ n x, a n x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 1)) {K : Set H} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n f =>
      antiWick V (a n) (ha n) (fun x => abs_le.mpr ⟨by linarith [ha₀ n x], ha₁ n x⟩) f) id atTop K := by
  let Q (n : ℕ) := antiWick V (a n) (ha n) (fun x => abs_le.mpr ⟨by linarith [ha₀ n x], ha₁ n x⟩)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨C, hCfin, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 3) hε₃
  have hl (c : H) : Tendsto (fun n => Q n c) atTop (𝓝 c) :=
    tendsto_antiWick_apply_of_mask_tendsto_one V a ha ha₀ ha₁ hlim c
  have hC : ∀ᶠ n in atTop, ∀ c ∈ C, dist (Q n c) c < ε / 3 := by
    apply hCfin.eventually_all.mpr
    intro c _
    exact (Metric.tendsto_nhds.mp (hl c)) (ε / 3) hε₃
  filter_upwards [hC] with n hn f hf
  have hc : ∃ c ∈ C, f ∈ Metric.ball c (ε / 3) := by
    simpa only [Set.mem_iUnion, exists_prop] using hcover hf
  obtain ⟨c, hcC, hfc⟩ := hc
  have hfc' : dist f c < ε / 3 := hfc
  have hQ : dist (Q n f) (Q n c) ≤ dist f c := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_antiWick_apply_le V (ha n) _ (f - c)
  have hn' := hn c hcC
  have ht := (dist_triangle (Q n f) (Q n c) f).trans
    (add_le_add le_rfl (dist_triangle (Q n c) c f))
  rw [dist_comm]
  change dist (Q n f) f < ε
  rw [dist_comm c f] at ht
  linarith

end Localization

/-- The manuscript's anti-Wick operator on Euclidean `L²`. -/
noncomputable def shortTimeAntiWick {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    (ψ : 𝓢(E, ℂ)) (hψ : (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (a : E × E → ℝ) (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) : SignalL2 E →L[ℂ] SignalL2 E :=
  antiWick (shortTimeFourierIsometry ψ hψ) a ha hb

/-- The matrix elements are invariant when the mask and the window are
    transported together. This is the anti-Wick pullback on `L²`. -/
theorem shortTimeAntiWick_pullback_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    (ψ : 𝓢(E, ℂ)) (hψ : (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (F : E ≃L[ℝ] E)
    (hF : MeasurePreserving F (volume : Measure E) volume)
    (hη : MeasurePreserving F.symm.toContinuousLinearMap.adjoint (volume : Measure E) volume)
    {a : E × E → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) (f g : SignalL2 E) :
    let ψF := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ F ψ
    let κ := Prod.map F F.symm.toContinuousLinearMap.adjoint
    let hκ := hF.prod hη
    ⟪shortTimeAntiWick ψF ((lintegral_sq_schwartz_pullback ψ F hF).trans hψ)
      (a ∘ κ) (ha.comp hκ.measurable) (fun z => hb (κ z)) (Lp.compMeasurePreserving F hF f),
      Lp.compMeasurePreserving F hF g⟫_ℂ = ⟪shortTimeAntiWick ψ hψ a ha hb f, g⟫_ℂ := by
  intro ψF κ hκ
  let P : PhaseL2 E →ₗᵢ[ℂ] PhaseL2 E := Lp.compMeasurePreservingₗᵢ ℂ κ hκ
  let VF := shortTimeFourierIsometry ψF ((lintegral_sq_schwartz_pullback ψ F hF).trans hψ)
  let V := shortTimeFourierIsometry ψ hψ
  have hcov (w : SignalL2 E) : VF (Lp.compMeasurePreserving F hF w) = P (V w) :=
    shortTimeFourierIsometry_pullback ψ hψ F hF hη w
  simp only [shortTimeAntiWick, antiWick, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  change ⟪realL2Multiplier (a ∘ κ) (ha.comp hκ.measurable) (fun z => hb (κ z))
    (VF (Lp.compMeasurePreserving F hF f)), VF (Lp.compMeasurePreserving F hF g)⟫_ℂ =
    ⟪realL2Multiplier a ha hb (V f), V g⟫_ℂ
  rw [hcov f, hcov g]
  have hmul : realL2Multiplier (a ∘ κ) (ha.comp hκ.measurable) (fun z => hb (κ z)) (P (V f)) =
      P (realL2Multiplier a ha hb (V f)) := realL2Multiplier_pullback hκ ha hb (V f)
  rw [hmul]
  exact P.inner_map_map _ _

noncomputable def antiWickMaskRadius (m : ℕ) : ℝ := 2 ^ (2 * m + 4)

private noncomputable def radialMaskProfile (r : ℝ) : ℝ := Real.smoothTransition (2 - r)

private theorem radialMaskProfile_mem_Icc (r : ℝ) : radialMaskProfile r ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem radialMaskProfile_eq_one {r : ℝ} (hr : r ≤ 1) : radialMaskProfile r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The expanding position and frequency masks, including the low-frequency
    exclusion at radius `antiWickMaskRadius m ⁻¹`. -/
noncomputable def expandingAntiWickMask {E : Type*} [NormedAddCommGroup E] (m : ℕ) (z : E × E) : ℝ := by
  classical
  exact if z.2 = 0 then 0 else
    radialMaskProfile (‖z.1‖ / antiWickMaskRadius m) * radialMaskProfile (‖z.2‖ / antiWickMaskRadius m) *
      radialMaskProfile ((antiWickMaskRadius m)⁻¹ / ‖z.2‖)

theorem expandingAntiWickMask_mem_Icc {E : Type*} [NormedAddCommGroup E] (m : ℕ) (z : E × E) :
    expandingAntiWickMask m z ∈ Set.Icc 0 1 := by
  classical
  have hx := radialMaskProfile_mem_Icc (‖z.1‖ / antiWickMaskRadius m)
  have hy := radialMaskProfile_mem_Icc (‖z.2‖ / antiWickMaskRadius m)
  have hlo := radialMaskProfile_mem_Icc ((antiWickMaskRadius m)⁻¹ / ‖z.2‖)
  unfold expandingAntiWickMask
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨mul_nonneg (mul_nonneg hx.1 hy.1) hlo.1,
      mul_le_one₀ (mul_le_one₀ hx.2 hy.1 hy.2) hlo.1 hlo.2⟩

theorem measurable_expandingAntiWickMask {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (m : ℕ) : Measurable (expandingAntiWickMask (E := E) m) := by
  classical
  have hprof : Continuous radialMaskProfile :=
    Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)
  unfold expandingAntiWickMask
  apply Measurable.ite (p := fun z : E × E => z.2 = 0)
    ((isClosed_eq continuous_snd continuous_const).measurableSet) measurable_const
  fun_prop

theorem eventually_expandingAntiWickMask_eq_one {E : Type*} [NormedAddCommGroup E]
    (z : E × E) (hz : z.2 ≠ 0) : ∀ᶠ m in atTop, expandingAntiWickMask m z = 1 := by
  have hR : Tendsto antiWickMaskRadius atTop atTop := by
    apply tendsto_atTop.mpr
    intro L
    have h := tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)) L
    filter_upwards [h] with m hm
    exact hm.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hzpos : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
  filter_upwards [tendsto_atTop.mp hR ‖z.1‖, tendsto_atTop.mp hR ‖z.2‖,
    tendsto_atTop.mp hR ‖z.2‖⁻¹] with m hx hy hlo
  have hm : 0 < antiWickMaskRadius m := pow_pos (by norm_num) _
  have hxi : (antiWickMaskRadius m)⁻¹ ≤ ‖z.2‖ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hzpos) hlo
  have hplateau₁ := radialMaskProfile_eq_one ((div_le_one hm).mpr hx)
  have hplateau₂ := radialMaskProfile_eq_one ((div_le_one hm).mpr hy)
  have hplateau₃ := radialMaskProfile_eq_one ((div_le_one hzpos).mpr hxi)
  simp only [expandingAntiWickMask, if_neg hz, hplateau₁, hplateau₂, hplateau₃, mul_one]

/-- Uniform strong exhaustion on the compact snapshot class for the
    manuscript's radii `Rₘ = Λₘ = 2^(2m+4)`. -/
theorem tendstoUniformlyOn_expandingAntiWick {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    (ψ : 𝓢(E, ℂ)) (hψ : (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (SignalL2 E)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun m f => shortTimeAntiWick ψ hψ (expandingAntiWickMask m)
      (measurable_expandingAntiWickMask m)
      (fun z => by rw [abs_of_nonneg (expandingAntiWickMask_mem_Icc m z).1]; exact
        (expandingAntiWickMask_mem_Icc m z).2) f) id atTop K := by
  apply tendstoUniformlyOn_antiWick_of_mask_tendsto_one (shortTimeFourierIsometry ψ hψ)
    expandingAntiWickMask measurable_expandingAntiWickMask
    (fun m z => (expandingAntiWickMask_mem_Icc m z).1)
    (fun m z => (expandingAntiWickMask_mem_Icc m z).2) _ hK
  have hzero : ∀ᵐ z : E × E ∂((volume : Measure E).prod (volume : Measure E)), z.2 ≠ 0 := by
    rw [ae_iff, show {z : E × E | ¬ z.2 ≠ 0} = Set.univ ×ˢ ({0} : Set E) by ext z; simp,
      Measure.prod_prod, measure_singleton, mul_zero]
  filter_upwards [hzero] with z hz
  have heq : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop] fun m => expandingAntiWickMask m z :=
    Eventually.mono (eventually_expandingAntiWickMask_eq_one z hz) fun _ hm => hm.symm
  exact tendsto_const_nhds.congr' heq

end NavierStokes
