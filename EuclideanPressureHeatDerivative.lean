import EuclideanPressureHeatKernel
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Spatial derivatives of the pressure heat kernel

Directional derivatives of the Gaussian are polynomial multiples of the
Gaussian. This gives spatial integrability at positive heat times and
allows Fourier differentiation in the Euclidean pressure representation.
-/

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

private noncomputable def directionalDerivative (d : V) (f : V → ℂ) (x : V) : ℂ :=
  fderiv ℝ f x d

private inductive GaussianPolynomial : (V → ℂ) → Prop
  | const (c : ℂ) : GaussianPolynomial (fun _ => c)
  | linear (A : V →L[ℝ] ℂ) : GaussianPolynomial A
  | add {f g} : GaussianPolynomial f → GaussianPolynomial g → GaussianPolynomial (fun x => f x + g x)
  | mul {f g} : GaussianPolynomial f → GaussianPolynomial g → GaussianPolynomial (fun x => f x * g x)

private theorem GaussianPolynomial.temperate {f : V → ℂ} (hf : GaussianPolynomial f) :
    Function.HasTemperateGrowth f := by
  induction hf with
  | const c => exact Function.HasTemperateGrowth.const c
  | linear A => exact A.hasTemperateGrowth
  | add _ _ ihf ihg => exact ihf.add ihg
  | mul _ _ ihf ihg => exact ihf.mul ihg

private theorem GaussianPolynomial.smooth {f : V → ℂ} (hf : GaussianPolynomial f) :
    ContDiff ℝ ∞ f := hf.temperate.1

private theorem directionalDerivative_add (d : V) {f g : V → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    directionalDerivative d (fun x => f x + g x) =
      fun x => directionalDerivative d f x + directionalDerivative d g x := by
  funext x
  exact congrArg (fun A : V →L[ℝ] ℂ => A d)
    ((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv

private theorem directionalDerivative_mul (d : V) {f g : V → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    directionalDerivative d (fun x => f x * g x) =
      fun x => directionalDerivative d f x * g x + f x * directionalDerivative d g x := by
  funext x
  have hm := fderiv_fun_mul (𝕜 := ℝ) (𝔸' := ℂ) (hf x) (hg x)
  calc
    directionalDerivative d (fun y => f y * g y) x =
        ((f x • fderiv ℝ g x + g x • fderiv ℝ f x : V →L[ℝ] ℂ)) d :=
      congrArg (fun A : V →L[ℝ] ℂ => A d) hm
    _ = _ := by
      change f x * directionalDerivative d g x + g x * directionalDerivative d f x = _
      ring

private theorem GaussianPolynomial.derivative {f : V → ℂ} (hf : GaussianPolynomial f) (d : V) :
    GaussianPolynomial (directionalDerivative d f) := by
  induction hf with
  | const c =>
    rw [show directionalDerivative d (fun _ => c) = fun _ => 0 by
      funext x
      simp [directionalDerivative]]
    exact .const 0
  | linear A =>
    rw [show directionalDerivative d (A : V → ℂ) = fun _ => A d by
      funext x
      simp [directionalDerivative, A.fderiv]]
    exact .const (A d)
  | add hf hg ihf ihg =>
    rw [directionalDerivative_add d (hf.smooth.differentiable (by simp)) (hg.smooth.differentiable (by simp))]
    exact ihf.add ihg
  | mul hf hg ihf ihg =>
    rw [directionalDerivative_mul d (hf.smooth.differentiable (by simp)) (hg.smooth.differentiable (by simp))]
    exact (ihf.mul hg).add (hf.mul ihg)

private noncomputable abbrev complexHeatKernel (t : ℝ) (x : V) : ℂ :=
  euclideanPressureHeatKernel t x

private theorem smooth_complexHeatKernel (t : ℝ) : ContDiff ℝ ∞ (complexHeatKernel t) := by
  have hs : ContDiff ℝ ∞ (fun x : V => ⟪x, x⟫_ℝ) := contDiff_id.inner ℝ contDiff_id
  have hg := (contDiff_const (c := (4 * Real.pi * t) ^ (-(3 / 2) : ℝ))).mul
    (Real.contDiff_exp.comp ((contDiff_const (c := -(4 * t)⁻¹)).mul hs))
  apply Complex.ofRealCLM.contDiff.comp
  simpa only [Function.comp_apply, euclideanPressureHeatKernel, real_inner_self_eq_norm_sq] using hg

private noncomputable def heatDerivativeFactor (t : ℝ) (d : V) : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((-(2 * (4 * t)⁻¹)) • innerSL ℝ d)

private theorem directionalDerivative_complexHeatKernel (t : ℝ) (d : V) :
    directionalDerivative d (complexHeatKernel t) =
      fun x => heatDerivativeFactor t d x * complexHeatKernel t x := by
  funext x
  have hinner := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have hexp := (hinner.const_mul (-(4 * t)⁻¹)).exp
  have hkernel := (hexp.const_mul ((4 * Real.pi * t) ^ (-(3 / 2) : ℝ)))
  have h := Complex.ofRealCLM.hasFDerivAt.comp x hkernel
  simp only [id_eq, real_inner_self_eq_norm_sq] at h
  change HasFDerivAt (complexHeatKernel t) _ x at h
  change fderiv ℝ (complexHeatKernel t) x d = _
  rw [h.fderiv]
  simp only [complexHeatKernel, euclideanPressureHeatKernel, heatDerivativeFactor,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, ← Complex.ofReal_mul]
  rw [real_inner_comm x d]
  congr 1
  ring

/-- Successive directional derivatives, with the first direction applied to the
    derivatives specified by the tail of the list. -/
noncomputable def euclideanHeatKernelDirectionalDerivatives (t : ℝ) : List V → V → ℂ
  | [] => complexHeatKernel t
  | d :: ds => directionalDerivative d (euclideanHeatKernelDirectionalDerivatives t ds)

private theorem heatKernelDirectionalDerivatives_factor (t : ℝ) (ds : List V) :
    ∃ f, GaussianPolynomial f ∧
      euclideanHeatKernelDirectionalDerivatives t ds = fun x => f x * complexHeatKernel t x := by
  induction ds with
  | nil => exact ⟨fun _ => 1, .const 1, by simp [euclideanHeatKernelDirectionalDerivatives]⟩
  | cons d ds ih =>
    obtain ⟨f, hf, h⟩ := ih
    refine ⟨fun x => directionalDerivative d f x + f x * heatDerivativeFactor t d x,
      (hf.derivative d).add (hf.mul (.linear _)), ?_⟩
    rw [euclideanHeatKernelDirectionalDerivatives, h,
      directionalDerivative_mul d (hf.smooth.differentiable (by simp))
        ((smooth_complexHeatKernel t).differentiable (by simp)),
      directionalDerivative_complexHeatKernel]
    funext x
    ring

theorem contDiff_euclideanHeatKernelDirectionalDerivatives (t : ℝ) (ds : List V) :
    ContDiff ℝ ∞ (euclideanHeatKernelDirectionalDerivatives t ds) := by
  obtain ⟨f, hf, h⟩ := heatKernelDirectionalDerivatives_factor t ds
  rw [h]
  exact hf.smooth.mul (smooth_complexHeatKernel t)

private theorem polynomial_times_gaussian_le {b : ℝ} (hb : 0 < b) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ n * Real.exp (-b * r ^ 2) ≤
      ((2 / b) ^ n * n.factorial) * Real.exp b := by
  have hs : 0 ≤ b * (1 + r ^ 2) := by positivity
  have hpow : (1 + r) ^ n ≤ (2 / b) ^ n * (b * (1 + r ^ 2)) ^ n := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have heq : 2 / b * (b * (1 + r ^ 2)) = 2 * (1 + r ^ 2) := by
      field_simp
    rw [heq]
    nlinarith [sq_nonneg (r - 1), sq_nonneg r]
  have hexp := (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp _ hs n)
  calc
    _ ≤ ((2 / b) ^ n * (b * (1 + r ^ 2)) ^ n) * Real.exp (-b * r ^ 2) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ ≤ ((2 / b) ^ n * (Real.exp (b * (1 + r ^ 2)) * n.factorial)) * Real.exp (-b * r ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (Real.exp_nonneg _)
    _ = _ := by
      rw [show ((2 / b) ^ n * (Real.exp (b * (1 + r ^ 2)) * n.factorial)) * Real.exp (-b * r ^ 2) =
          ((2 / b) ^ n * n.factorial) * (Real.exp (b * (1 + r ^ 2)) * Real.exp (-b * r ^ 2)) by ring,
        ← Real.exp_add, show b * (1 + r ^ 2) + -b * r ^ 2 = b by ring]

private theorem GaussianPolynomial.exists_norm_mul_heat_le {f : V → ℂ} (hf : GaussianPolynomial f)
    {t : ℝ} (ht : 0 < t) :
    ∃ A ≥ 0, ∀ x, ‖f x * complexHeatKernel t x‖ ≤ A * Real.exp (-((4 * t)⁻¹ / 2) * ‖x‖ ^ 2) := by
  let b : ℝ := (4 * t)⁻¹ / 2
  let a : ℝ := (4 * Real.pi * t) ^ (-(3 / 2) : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨n, C, hC₀, hC⟩ := hf.temperate.norm_iteratedFDeriv_le_uniform 0
  have hbound (x : V) : ‖f x‖ ≤ C * (1 + ‖x‖) ^ n := by
    simpa only [norm_iteratedFDeriv_zero] using hC 0 le_rfl x
  let B := ((2 / b) ^ n * n.factorial) * Real.exp b
  refine ⟨C * a * B, mul_nonneg (mul_nonneg hC₀ ha) (by dsimp only [B]; positivity), fun x => ?_⟩
  have hGauss : ‖complexHeatKernel t x‖ = a * Real.exp (-b * ‖x‖ ^ 2) * Real.exp (-b * ‖x‖ ^ 2) := by
    rw [complexHeatKernel, Complex.norm_real, euclideanPressureHeatKernel, Real.norm_of_nonneg (by positivity)]
    change a * Real.exp (-(4 * t)⁻¹ * ‖x‖ ^ 2) = _
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [b]
    ring
  change ‖f x * complexHeatKernel t x‖ ≤ (C * a * B) * Real.exp (-b * ‖x‖ ^ 2)
  rw [norm_mul, hGauss]
  calc
    _ ≤ (C * (1 + ‖x‖) ^ n) * (a * Real.exp (-b * ‖x‖ ^ 2) * Real.exp (-b * ‖x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (hbound x) (by positivity)
    _ = (C * a) * ((1 + ‖x‖) ^ n * Real.exp (-b * ‖x‖ ^ 2)) * Real.exp (-b * ‖x‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (polynomial_times_gaussian_le hb n (norm_nonneg x))
        (mul_nonneg hC₀ ha)) (Real.exp_nonneg _)

private theorem GaussianPolynomial.integrable_mul_heat {f : V → ℂ} (hf : GaussianPolynomial f)
    {t : ℝ} (ht : 0 < t) : Integrable (fun x => f x * complexHeatKernel t x) := by
  let b : ℝ := (4 * t)⁻¹ / 2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨A, _, hA⟩ := hf.exists_norm_mul_heat_le ht
  have hi : Integrable (fun x : V => Real.exp (-b * ‖x‖ ^ 2)) := by
    have h' := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (b : ℂ)) (by simpa only [Complex.ofReal_re] using hb) 0 (0 : V)).norm
    simpa only [mul_zero, zero_mul, add_zero, Complex.norm_exp, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re] using h'
  exact (hi.smul A).mono'
    (hf.smooth.continuous.mul (smooth_complexHeatKernel t).continuous).aestronglyMeasurable
    (.of_forall hA)

/-- Every successive spatial derivative of the Gaussian is integrable in space
    at positive heat time. -/
theorem integrable_euclideanHeatKernelDirectionalDerivatives {t : ℝ} (ht : 0 < t) (ds : List V) :
    Integrable (euclideanHeatKernelDirectionalDerivatives t ds) := by
  obtain ⟨f, hf, h⟩ := heatKernelDirectionalDerivatives_factor t ds
  rw [h]
  exact hf.integrable_mul_heat ht

theorem euclidean_norm_clm_le_basis_sum (A : V →L[ℝ] ℂ) :
    ‖A‖ ≤ ∑ i : Fin 3, ‖A (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  apply A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro z
  have hez : A z = ∑ i, z.ofLp i • A (e i) := by
    have h := congrArg (fun x : V => A x) (e.sum_repr z).symm
    simpa only [e, EuclideanSpace.basisFun_repr, map_sum, map_smul] using h
  rw [hez]
  calc
    _ ≤ ∑ i, ‖z.ofLp i • A (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖A (e i)‖ * ‖z‖ := Finset.sum_le_sum fun i _ => by
      let zi : ℝ := z.ofLp i
      change ‖(↑zi : ℂ) * A (e i)‖ ≤ _
      rw [norm_mul, Complex.norm_real, mul_comm ‖zi‖]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z i) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem integrable_fderiv_heatKernelDirectionalDerivatives {t : ℝ}
    (ht : 0 < t) (ds : List V) :
    Integrable (fderiv ℝ (euclideanHeatKernelDirectionalDerivatives t ds)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hsum : Integrable (fun x =>
      ∑ i : Fin 3, ‖euclideanHeatKernelDirectionalDerivatives t (e i :: ds) x‖) :=
    integrable_finset_sum _ fun i _ => (integrable_euclideanHeatKernelDirectionalDerivatives ht (e i :: ds)).norm
  exact hsum.mono' (((contDiff_euclideanHeatKernelDirectionalDerivatives t ds).continuous_fderiv
    (by simp)).aestronglyMeasurable) (.of_forall fun x => euclidean_norm_clm_le_basis_sum _)

private theorem fourier_directionalDerivative (d : V) {f : V → ℂ}
    (hf : Integrable f) (hfd : Differentiable ℝ f) (hI : Integrable (fderiv ℝ f)) (ξ : V) :
    𝓕 (directionalDerivative d f) ξ =
      (2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, d⟫_ℝ : ℂ)) * 𝓕 f ξ := by
  let A := ContinuousLinearMap.apply ℝ ℂ d
  have hinner : Continuous (fun x : V => ⟪x, ξ⟫_ℝ) :=
    (innerSL ℝ ξ).continuous.congr fun x => (real_inner_comm ξ x).symm
  have hchar : Continuous (fun x : V => (↑(𝐞 (-⟪x, ξ⟫_ℝ)) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp hinner.neg)
  have hi : Integrable (fun x : V => 𝐞 (-⟪x, ξ⟫_ℝ) • fderiv ℝ f x) := by
    change Integrable (fun x : V => (↑(𝐞 (-⟪x, ξ⟫_ℝ)) : ℂ) • fderiv ℝ f x)
    apply hI.bdd_smul (𝕜 := ℂ) 1 hchar.aestronglyMeasurable
    exact .of_forall fun x => (Circle.norm_coe _).le
  calc
    𝓕 (directionalDerivative d f) ξ = A (𝓕 (fderiv ℝ f) ξ) := by
      rw [Real.fourier_eq, Real.fourier_eq, ← A.integral_comp_comm hi]
      rfl
    _ = _ := by
      rw [Real.fourier_fderiv hf hfd hI]
      change (VectorFourier.fourierSMulRight (-innerSL ℝ) (𝓕 f) ξ) d = _
      rw [VectorFourier.fourierSMulRight_apply]
      change -(2 * (Real.pi : ℂ) * Complex.I) • (-⟪ξ, d⟫_ℝ) • 𝓕 f ξ = _
      simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, mul_assoc]

/-- Each directional derivative contributes its own linear Fourier multiplier. -/
theorem fourier_euclideanHeatKernelDirectionalDerivatives {t : ℝ} (ht : 0 < t) (ds : List V) (ξ : V) :
    𝓕 (euclideanHeatKernelDirectionalDerivatives t ds) ξ =
      (ds.map (fun d => 2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, d⟫_ℝ : ℂ))).prod *
        Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  induction ds with
  | nil => simpa only [euclideanHeatKernelDirectionalDerivatives, List.map_nil, List.prod_nil, one_mul]
      using fourier_euclideanPressureHeatKernel ht ξ
  | cons d ds ih =>
    rw [euclideanHeatKernelDirectionalDerivatives, fourier_directionalDerivative d
      (integrable_euclideanHeatKernelDirectionalDerivatives ht ds)
      ((contDiff_euclideanHeatKernelDirectionalDerivatives t ds).differentiable (by simp))
      (integrable_fderiv_heatKernelDirectionalDerivatives ht ds), ih, List.map_cons, List.prod_cons]
    simp only [mul_assoc]

/-- The mode of an integral against a spatial derivative of the Gaussian on
    a periodic lift uses the same multiplier in the transformed chart. -/
theorem periodicFourierCoeff_euclideanHeatKernelDirectionalDerivatives (L : V →L[ℝ] V)
    {t : ℝ} (ht : 0 < t) (ds : List V) {f : Space → ℂ} (hf : Continuous f)
    (hper : ∀ x i, f (x + basis i) = f x) (k : WaveVector) :
    let ξ := L.adjoint (euclideanWaveVector k)
    periodicFourierCoeff
      (euclideanConvolutionOfPeriodic L (euclideanHeatKernelDirectionalDerivatives t ds) f) k =
      ((ds.map (fun d => 2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, d⟫_ℝ : ℂ))).prod *
        Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ))) * periodicFourierCoeff f k := by
  dsimp only
  rw [periodicFourierCoeff_euclideanConvolutionOfPeriodic_eq_fourier L
    (integrable_euclideanHeatKernelDirectionalDerivatives ht ds)
    (contDiff_euclideanHeatKernelDirectionalDerivatives t ds).continuous.measurable hf hper,
    fourier_euclideanHeatKernelDirectionalDerivatives ht]

private theorem directionalDerivative_scaled (d : V) {f : V → ℂ}
    (hf : Differentiable ℝ f) (a r : ℝ) :
    directionalDerivative d (fun x => a • f (r • x)) =
      fun x => (a * r) • directionalDerivative d f (r • x) := by
  let L : V →L[ℝ] V := r • ContinuousLinearMap.id ℝ V
  funext x
  have h := (((hf (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_smul a)
  change HasFDerivAt (fun y => a • f (r • y)) _ x at h
  simp only [directionalDerivative, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, L, ContinuousLinearMap.id_apply, map_smul]
  exact smul_smul a r _

private theorem complexHeatKernel_sq_scale (r : ℝ) (hr : 0 < r) (x : V) :
    complexHeatKernel (r ^ 2) x = (r⁻¹ ^ 3) • complexHeatKernel 1 (r⁻¹ • x) := by
  rw [complexHeatKernel, complexHeatKernel, euclideanPressureHeatKernel, euclideanPressureHeatKernel,
    Complex.real_smul, ← Complex.ofReal_mul]
  have ha : (4 * Real.pi * r ^ 2) ^ (-(3 / 2) : ℝ) =
      r⁻¹ ^ 3 * (4 * Real.pi * 1) ^ (-(3 / 2) : ℝ) := by
    have hthree : r ^ (3 : ℝ) = r ^ (3 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast r 3
    rw [mul_one, Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) (sq_nonneg r),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      show (↑(2 : ℕ) : ℝ) * -(3 / 2) = -(3 : ℝ) by norm_num,
      Real.rpow_neg hr.le, hthree, ← inv_pow, mul_comm]
  have he : -(4 * r ^ 2)⁻¹ * ‖x‖ ^ 2 = -(4 * 1)⁻¹ * ‖r⁻¹ • x‖ ^ 2 := by
    rw [mul_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, mul_inv, inv_pow]
    ring
  rw [ha, he, mul_assoc]

/-- At heat time `r^2`, a derivative of order `m` scales by `r^(-3-m)`
    under the dilation `x ↦ x/r`. -/
theorem euclideanHeatKernelDirectionalDerivatives_sq_scale (r : ℝ) (hr : 0 < r) (ds : List V) (x : V) :
    euclideanHeatKernelDirectionalDerivatives (r ^ 2) ds x =
      r⁻¹ ^ (3 + ds.length) • euclideanHeatKernelDirectionalDerivatives 1 ds (r⁻¹ • x) := by
  induction ds generalizing x with
  | nil => exact complexHeatKernel_sq_scale r hr x
  | cons d ds ih =>
    rw [euclideanHeatKernelDirectionalDerivatives, funext ih,
      directionalDerivative_scaled d
        ((contDiff_euclideanHeatKernelDirectionalDerivatives 1 ds).differentiable (by simp))]
    simp only [List.length_cons, ← Nat.add_assoc, pow_succ, euclideanHeatKernelDirectionalDerivatives]

/-- The Gaussian bound for (m) spatial derivatives has the heat scaling
    (t^{-(3+m)/2}). -/
theorem exists_norm_euclideanHeatKernelDirectionalDerivatives_le (ds : List V) :
    ∃ C ≥ 0, ∀ t : ℝ, 0 < t → ∀ x,
      ‖euclideanHeatKernelDirectionalDerivatives t ds x‖ ≤
        C * (t ^ (-((3 + ds.length : ℕ) : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 8) * t⁻¹)) := by
  obtain ⟨f, hf, h⟩ := heatKernelDirectionalDerivatives_factor 1 ds
  obtain ⟨C, hC, hbound⟩ := hf.exists_norm_mul_heat_le (show (0 : ℝ) < 1 by norm_num)
  refine ⟨C, hC, fun t ht x => ?_⟩
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.2 ht
  have hrsq : r ^ 2 = t := Real.sq_sqrt ht.le
  have hscale := euclideanHeatKernelDirectionalDerivatives_sq_scale r hr ds x
  rw [hrsq, h] at hscale
  have hpow : r⁻¹ ^ (3 + ds.length) = t ^ (-((3 + ds.length : ℕ) : ℝ) / 2) := by
    rw [inv_pow, ← Real.rpow_natCast r, show r = Real.sqrt t from rfl, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
    congr 1
    ring
  have hexp : -((4 * (1 : ℝ))⁻¹ / 2) * ‖r⁻¹ • x‖ ^ 2 = -(‖x‖ ^ 2 / 8) * t⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow, hrsq]
    norm_num
    ring
  rw [hscale, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _)]
  calc
    _ ≤ r⁻¹ ^ (3 + ds.length) * (C * Real.exp (-((4 * (1 : ℝ))⁻¹ / 2) * ‖r⁻¹ • x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hbound _) (by positivity)
    _ = _ := by rw [hpow, hexp]; ring

/-- Spatial integration removes the dimension factor in the Gaussian scaling law. -/
theorem integral_norm_euclideanHeatKernelDirectionalDerivatives_sq_scale
    (r : ℝ) (hr : 0 < r) (ds : List V) :
    (∫ x, ‖euclideanHeatKernelDirectionalDerivatives (r ^ 2) ds x‖) =
      r⁻¹ ^ ds.length * ∫ x, ‖euclideanHeatKernelDirectionalDerivatives 1 ds x‖ := by
  simp only [euclideanHeatKernelDirectionalDerivatives_sq_scale r hr, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _), integral_const_mul]
  rw [(volume : Measure V).integral_comp_smul_of_nonneg
    (fun x => ‖euclideanHeatKernelDirectionalDerivatives 1 ds x‖) r⁻¹ (hR := inv_nonneg.mpr hr.le)]
  have hdim : Module.finrank ℝ V = 3 := by simp [finrank_euclideanSpace]
  rw [hdim, smul_eq_mul, pow_add]
  calc
    _ = (r⁻¹ ^ 3 * (r⁻¹ ^ 3)⁻¹) *
        (r⁻¹ ^ ds.length * ∫ x, ‖euclideanHeatKernelDirectionalDerivatives 1 ds x‖) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hr.ne')), one_mul]

/-- The spatial `L¹` norm of the third derivative is integrable over heat
    times bounded away from zero. -/
theorem integrableOn_integral_norm_euclideanHeatKernelDirectionalDerivatives_three
    {ε : ℝ} (hε : 0 < ε) (d₁ d₂ d₃ : V) :
    IntegrableOn (fun t : ℝ => ∫ x, ‖euclideanHeatKernelDirectionalDerivatives t [d₁, d₂, d₃] x‖)
      (Set.Ioi ε) := by
  let C := ∫ x, ‖euclideanHeatKernelDirectionalDerivatives 1 [d₁, d₂, d₃] x‖
  have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) hε).smul C
  apply h.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi ε))] with t ht
  have ht₀ : 0 < t := hε.trans ht
  have hscale := integral_norm_euclideanHeatKernelDirectionalDerivatives_sq_scale (Real.sqrt t)
    (Real.sqrt_pos.2 ht₀) [d₁, d₂, d₃]
  rw [Real.sq_sqrt ht₀.le] at hscale
  change C * t ^ (-(3 / 2) : ℝ) = _
  rw [hscale, show [d₁, d₂, d₃].length = 3 from rfl, inv_pow,
    ← Real.rpow_natCast (Real.sqrt t) 3, Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht₀.le, ← Real.rpow_neg ht₀.le,
    show -((1 / 2 : ℝ) * ↑(3 : ℕ)) = -(3 / 2) by norm_num, mul_comm]

theorem continuousOn_euclideanHeatKernelDirectionalDerivatives (ds : List V) :
    ContinuousOn (fun z : ℝ × V => euclideanHeatKernelDirectionalDerivatives z.1 ds z.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  let S := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set V)
  let r (z : ℝ × V) := (Real.sqrt z.1)⁻¹
  have ht (z : ℝ × V) (hz : z ∈ S) : 0 < z.1 := hz.1
  have hr : ContinuousOn r S := (Real.continuous_sqrt.comp continuous_fst).continuousOn.inv₀
    (fun z hz => (Real.sqrt_pos.2 (ht z hz)).ne')
  have hrC := Complex.ofRealCLM.continuous.comp_continuousOn (hr.pow (3 + ds.length))
  have hscaled := hrC.mul
    ((contDiff_euclideanHeatKernelDirectionalDerivatives 1 ds).continuous.comp_continuousOn
      (hr.smul continuous_snd.continuousOn))
  exact hscaled.congr fun z hz => by
    have h := euclideanHeatKernelDirectionalDerivatives_sq_scale (Real.sqrt z.1)
      (Real.sqrt_pos.2 (ht z hz)) ds z.2
    simpa only [Real.sq_sqrt (ht z hz).le, Complex.real_smul, r] using h

theorem continuousOn_fderiv_euclideanHeatKernelDirectionalDerivatives_time (ds : List V) (x : V) :
    ContinuousOn (fun t : ℝ => fderiv ℝ (euclideanHeatKernelDirectionalDerivatives t ds) x)
      (Set.Ioi 0) := by
  let r (t : ℝ) := (Real.sqrt t)⁻¹
  have hr : ContinuousOn r (Set.Ioi 0) := Real.continuous_sqrt.continuousOn.inv₀
    (fun t ht => (Real.sqrt_pos.2 ht).ne')
  have hunit := (contDiff_euclideanHeatKernelDirectionalDerivatives 1 ds).continuous_fderiv (by simp)
  have hscaled := (hr.pow (3 + ds.length + 1)).smul
    (hunit.comp_continuousOn (hr.smul (continuousOn_const (c := x))))
  apply hscaled.congr
  intro t ht
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  have heq := funext (euclideanHeatKernelDirectionalDerivatives_sq_scale
    (Real.sqrt t) (Real.sqrt_pos.2 ht) ds)
  rw [hsq] at heq
  ext d
  change directionalDerivative d (euclideanHeatKernelDirectionalDerivatives t ds) x =
    r t ^ (3 + ds.length + 1) • directionalDerivative d (euclideanHeatKernelDirectionalDerivatives 1 ds) (r t • x)
  rw [heq]
  exact congrFun (directionalDerivative_scaled d
    ((contDiff_euclideanHeatKernelDirectionalDerivatives 1 ds).differentiable (by simp)) (r t ^ (3 + ds.length)) (r t)) x

private theorem integrable_heatKernel_thirdDerivative_prod {ε : ℝ} (hε : 0 < ε) (d₁ d₂ d₃ : V) :
    Integrable (fun z : ℝ × V => euclideanHeatKernelDirectionalDerivatives z.1 [d₁, d₂, d₃] z.2)
      (((volume : Measure ℝ).restrict (Set.Ioi ε)).prod (volume : Measure V)) := by
  have hc : ContinuousOn (fun z : ℝ × V => euclideanHeatKernelDirectionalDerivatives z.1 [d₁, d₂, d₃] z.2)
      (Set.Ioi ε ×ˢ Set.univ) :=
    (continuousOn_euclideanHeatKernelDirectionalDerivatives [d₁, d₂, d₃]).mono
      (fun _ hz => ⟨hε.trans hz.1, hz.2⟩)
  have hm : AEStronglyMeasurable (fun z : ℝ × V =>
      euclideanHeatKernelDirectionalDerivatives z.1 [d₁, d₂, d₃] z.2)
      (((volume : Measure ℝ).restrict (Set.Ioi ε)).prod (volume : Measure V)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure V)), Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi ε))] with t ht
    exact integrable_euclideanHeatKernelDirectionalDerivatives (hε.trans ht) [d₁, d₂, d₃]
  · exact integrableOn_integral_norm_euclideanHeatKernelDirectionalDerivatives_three hε d₁ d₂ d₃

/-- Integration of the third spatial derivative from a positive heat time
    gives the regularized pressure kernel for the three chosen directions. -/
noncomputable def regularizedEuclideanPressureGradientKernel (ε : ℝ) (d₁ d₂ d₃ : V) (x : V) : ℂ :=
  ∫ t in Set.Ioi ε, euclideanHeatKernelDirectionalDerivatives t [d₁, d₂, d₃] x

theorem integrable_regularizedEuclideanPressureGradientKernel {ε : ℝ} (hε : 0 < ε)
    (d₁ d₂ d₃ : V) : Integrable (regularizedEuclideanPressureGradientKernel ε d₁ d₂ d₃) :=
  (integrable_heatKernel_thirdDerivative_prod hε d₁ d₂ d₃).integral_prod_right

/-- Fubini transfers the Fourier transform of the regularized kernel to
    the integral of its heat multipliers. -/
theorem fourier_regularizedEuclideanPressureGradientKernel {ε : ℝ} (hε : 0 < ε) (d₁ d₂ d₃ ξ : V) :
    𝓕 (regularizedEuclideanPressureGradientKernel ε d₁ d₂ d₃) ξ =
      ∫ t in Set.Ioi ε,
        (([d₁, d₂, d₃].map (fun d => 2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, d⟫_ℝ : ℂ))).prod *
          Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
  let K (t : ℝ) := euclideanHeatKernelDirectionalDerivatives t [d₁, d₂, d₃]
  let μ := (volume : Measure ℝ).restrict (Set.Ioi ε)
  let χ (x : V) : ℂ := ↑(𝐞 (-⟪x, ξ⟫_ℝ))
  have hinner : Continuous (fun x : V => ⟪x, ξ⟫_ℝ) :=
    (innerSL ℝ ξ).continuous.congr fun x => (real_inner_comm ξ x).symm
  have hχ : Continuous χ :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp hinner.neg)
  have hi : Integrable (fun z : ℝ × V => χ z.2 * K z.1 z.2) (μ.prod (volume : Measure V)) :=
    (integrable_heatKernel_thirdDerivative_prod hε d₁ d₂ d₃).bdd_smul (𝕜 := ℂ) 1
      (hχ.comp continuous_snd).aestronglyMeasurable (.of_forall fun z => (Circle.norm_coe _).le)
  have hiFlip : Integrable (Function.uncurry (fun (x : V) (t : ℝ) => χ x * K t x))
      ((volume : Measure V).prod μ) := hi.swap
  rw [Real.fourier_eq]
  calc
    _ = ∫ x, ∫ t, χ x * K t x ∂μ := by
      apply integral_congr_ae
      exact .of_forall fun x => (integral_const_mul (χ x) (fun t => K t x)).symm
    _ = ∫ t, (∫ x, χ x * K t x) ∂μ := integral_integral_swap hiFlip
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi ε))] with t ht
      change (∫ x : V, 𝐞 (-⟪x, ξ⟫_ℝ) • K t x) = _
      rw [← Real.fourier_eq, fourier_euclideanHeatKernelDirectionalDerivatives (hε.trans ht)]

/-- At nonzero frequency the time integral contributes the inverse Laplacian
    multiplier and a heat factor at the lower endpoint. -/
theorem fourier_regularizedEuclideanPressureGradientKernel_ne_zero {ε : ℝ} (hε : 0 < ε)
    (d₁ d₂ d₃ : V) {ξ : V} (hξ : ξ ≠ 0) :
    let a : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
    𝓕 (regularizedEuclideanPressureGradientKernel ε d₁ d₂ d₃) ξ =
      ([d₁, d₂, d₃].map (fun d => 2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, d⟫_ℝ : ℂ))).prod /
        (a : ℂ) * Complex.exp (-(a : ℂ) * (ε : ℂ)) := by
  intro a
  let P := ([d₁, d₂, d₃].map (fun d => 2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, d⟫_ℝ : ℂ))).prod
  have ha : 0 < a := by dsimp only [a]; positivity
  have hneg : (-(a : ℂ)).re < 0 := by simpa only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero] using ha
  have hcast (t : ℝ) : -((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) = -(a : ℂ) * (t : ℂ) := by
    dsimp only [a]
    push_cast
    ring
  rw [fourier_regularizedEuclideanPressureGradientKernel hε]
  simp only [hcast]
  change (∫ t in Set.Ioi ε, P * Complex.exp (-(a : ℂ) * (t : ℂ))) = P / (a : ℂ) * _
  calc
    _ = P * ∫ t in Set.Ioi ε, Complex.exp (-(a : ℂ) * (t : ℂ)) :=
      integral_const_mul P _
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi hneg ε]
      field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

/-- The integrated kernel annihilates the constant mode. -/
theorem fourier_regularizedEuclideanPressureGradientKernel_zero {ε : ℝ} (hε : 0 < ε)
    (d₁ d₂ d₃ : V) :
    𝓕 (regularizedEuclideanPressureGradientKernel ε d₁ d₂ d₃) 0 = 0 := by
  rw [fourier_regularizedEuclideanPressureGradientKernel hε]
  simp

end NavierStokes
