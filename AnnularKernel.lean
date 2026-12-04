import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# Schur bounds for annular kernels

The row and column estimates apply to a Fourier kernel after multiplication
by the output Sobolev weight. The estimates are stated for extended norms
so they also certify finiteness of the output integral.
-/

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

private theorem ennreal_half_pow_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem lintegral_mul_sq_le {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {k f : Y → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ y, k y * f y ∂ν) ^ (2 : ℕ) ≤ (∫⁻ y, k y ∂ν) * ∫⁻ y, k y * f y ^ (2 : ℕ) ∂ν := by
  let a (y : Y) := k y ^ (1 / 2 : ℝ)
  have ha : Measurable a := by fun_prop
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    ha.aemeasurable (ha.mul hf).aemeasurable
  have hleft (y : Y) : (a * (a * f)) y = k y * f y := by
    change a y * (a y * f y) = k y * f y
    rw [← mul_assoc, ← pow_two, ennreal_half_pow_sq]
  have hright (y : Y) : (a y * f y) ^ (2 : ℝ) = k y * f y ^ (2 : ℕ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, mul_pow,
      ennreal_half_pow_sq]
  have hsq (y : Y) : a y ^ (2 : ℝ) = k y := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ennreal_half_pow_sq]
  change (∫⁻ y, (a * (a * f)) y ∂ν) ≤
    (∫⁻ y, a y ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
      (∫⁻ y, (a y * f y) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) at h
  simp only [hleft, hsq, hright] at h
  simpa only [mul_pow, ennreal_half_pow_sq] using (pow_le_pow_left' h 2)

theorem lintegral_kernel_schur {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {K : X × Y → ℝ≥0∞}
    (hK : Measurable K) {f : Y → ℝ≥0∞} (hf : Measurable f) {A B : ℝ≥0∞}
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, K (x, y) ∂ν) ≤ A)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, K (x, y) ∂μ) ≤ B) :
    (∫⁻ x, (∫⁻ y, K (x, y) * f y ∂ν) ^ (2 : ℕ) ∂μ) ≤
      (A * B) * ∫⁻ y, f y ^ (2 : ℕ) ∂ν := by
  have hprod : Measurable (Function.uncurry (fun x y => K (x, y) * f y ^ (2 : ℕ))) :=
    hK.mul ((hf.comp measurable_snd).pow_const _)
  calc
    _ ≤ ∫⁻ x, A * (∫⁻ y, K (x, y) * f y ^ (2 : ℕ) ∂ν) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hrow] with x hx
      exact (lintegral_mul_sq_le ν (hK.comp (measurable_const.prodMk measurable_id)) hf).trans
        (mul_le_mul_left hx _)
    _ = A * (∫⁻ x, ∫⁻ y, K (x, y) * f y ^ (2 : ℕ) ∂ν ∂μ) := by
      rw [lintegral_const_mul]
      exact hprod.lintegral_prod_right
    _ = A * (∫⁻ y, ∫⁻ x, K (x, y) * f y ^ (2 : ℕ) ∂μ ∂ν) := by
      rw [lintegral_lintegral_swap hprod.aemeasurable]
    _ ≤ A * (∫⁻ y, B * f y ^ (2 : ℕ) ∂ν) := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [hcol] with y hy
      have hslice : Measurable (fun x => K (x, y)) := hK.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_mul_const _ hslice]
      exact mul_le_mul_left hy _
    _ = _ := by rw [lintegral_const_mul _ (hf.pow_const _), mul_assoc]

/-- Schur's estimate for a Bochner kernel operator dominated by `K`. The
    kernel estimate can include a Sobolev weight on its output variable. -/
theorem lintegral_norm_kernel_operator_le {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {K : X × Y → ℝ≥0∞}
    (hK : Measurable K) {f : Y → E} (hf : Measurable f) {A B : ℝ≥0∞}
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, K (x, y) ∂ν) ≤ A)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, K (x, y) ∂μ) ≤ B) {g : X → Y → F}
    (hg : ∀ x y, ‖g x y‖ₑ ≤ K (x, y) * ‖f y‖ₑ) :
    (∫⁻ x, ‖∫ y, g x y ∂ν‖ₑ ^ (2 : ℕ) ∂μ) ≤
      (A * B) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ν := by
  refine le_trans (lintegral_mono fun x => pow_le_pow_left' ?_ 2)
    (lintegral_kernel_schur hK (continuous_enorm.measurable.comp hf) hrow hcol)
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (hg x))

/-- If the kernel norm is bounded by a nonnegative integrable function of
    the displacement, both Schur constants are bounded by its integral. -/
theorem lintegral_norm_difference_kernel_le {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {k : E → ℝ} (hk : Measurable k) (hki : Integrable k μ) (hk0 : ∀ z, 0 ≤ k z)
    {f : E → F} (hf : Measurable f) {g : E → E → F}
    (hg : ∀ x y, ‖g x y‖ ≤ k (x - y) * ‖f y‖) :
    (∫⁻ x, ‖∫ y, g x y ∂μ‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal (∫ z, k z ∂μ) ^ (2 : ℕ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂μ := by
  let p (z : E) := ENNReal.ofReal (k z)
  let K (q : E × E) := p (q.1 - q.2)
  have hp : Measurable p := hk.ennreal_ofReal
  have hK : Measurable K := hp.comp (measurable_fst.sub measurable_snd)
  have hmass : (∫⁻ z, p z ∂μ) = ENNReal.ofReal (∫ z, k z ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hki (Filter.Eventually.of_forall hk0)).symm
  have hcol (y : E) : (∫⁻ x, K (x, y) ∂μ) = ENNReal.ofReal (∫ z, k z ∂μ) := by
    exact ((measurePreserving_sub_right μ y).lintegral_comp hp).trans hmass
  have hrow (x : E) : (∫⁻ y, K (x, y) ∂μ) = ENNReal.ofReal (∫ z, k z ∂μ) := by
    have h := ((measurePreserving_add_left μ x).comp μ.measurePreserving_neg).lintegral_comp hp
    simpa only [K, Function.comp_apply, sub_eq_add_neg, hmass] using h
  rw [pow_two]
  apply lintegral_norm_kernel_operator_le hK hf
    (Filter.Eventually.of_forall fun x => (hrow x).le) (Filter.Eventually.of_forall fun y => (hcol y).le)
  intro x y
  simpa only [K, p, ENNReal.ofReal_mul (hk0 _), ofReal_norm] using ENNReal.ofReal_le_ofReal (hg x y)

/-- Separated Fourier multipliers around a spatial cutoff. Here `φ` is the
    Fourier transform of the cutoff profile, `a` includes the two multipliers
    and the output weight, and `R` is the spatial cutoff radius. -/
theorem scaled_smul_kernel_schur_with_moment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] [μ.IsNegInvariant] [μ.HasTemperateGrowth]
    (φ : 𝓢(E, ℂ)) {a : E → E → ℂ} {C δ R : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hR : 1 ≤ R)
    (N m : ℕ) (hgap : ∀ x y, N ≠ 0 → a x y ≠ 0 → δ ≤ ‖x - y‖)
    (hweight : ∀ x y, ‖a x y‖ ≤ C * (1 + ‖x - y‖ ^ m))
    {f : E → F} (hf : Measurable f) :
    let M : ℝ := ∫ z, ‖z‖ ^ N * (1 + ‖z‖ ^ m) * ‖φ z‖ ∂μ
    (∫⁻ x, ‖∫ y, ((R ^ Module.finrank ℝ E : ℝ) : ℂ) •
        ((a x y * φ (R • (x - y))) • f y) ∂μ‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal (C * (R * δ)⁻¹ ^ N * M) ^ (2 : ℕ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂μ := by
  intro M
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let ψ (z : E) := ‖z‖ ^ N * (1 + ‖z‖ ^ m) * ‖φ z‖
  have hψ : Integrable ψ μ := by
    have heq : ψ = fun z => ‖z‖ ^ N * ‖φ z‖ + ‖z‖ ^ (N + m) * ‖φ z‖ := by
      funext z
      simp only [ψ, pow_add]
      ring
    rw [heq]
    exact (φ.integrable_pow_mul μ N).add (φ.integrable_pow_mul μ (N + m))
  let D := R ^ Module.finrank ℝ E
  let c := C * (R * δ)⁻¹ ^ N
  have hD : 0 < D := pow_pos hRp _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let k (z : E) := D * (c * ψ (R • z))
  have hψcont : Continuous ψ := by dsimp [ψ]; fun_prop
  have hk : Measurable (fun z => ENNReal.ofReal (k z)) := by
    apply Measurable.ennreal_ofReal
    dsimp [k]
    fun_prop
  have hkint : Integrable k μ := ((hψ.comp_smul hRp.ne').const_mul c).const_mul D
  have hknonneg (z : E) : 0 ≤ k z := by
    dsimp [k, ψ]
    positivity
  have hkMass : (∫⁻ z, ENNReal.ofReal (k z) ∂μ) = ENNReal.ofReal (c * M) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hkint (Filter.Eventually.of_forall hknonneg)]
    congr 1
    change (∫ z, D * (c * ψ (R • z)) ∂μ) = _
    rw [integral_const_mul, integral_const_mul,
      μ.integral_comp_smul_of_nonneg ψ R (hR := hRp.le)]
    change D * (c * (D⁻¹ * M)) = c * M
    field_simp [hD.ne']
  let K (q : E × E) := ENNReal.ofReal (k (q.1 - q.2))
  have hK : Measurable K := hk.comp (measurable_fst.sub measurable_snd)
  have hcol (y : E) : (∫⁻ x, K (x, y) ∂μ) = ENNReal.ofReal (c * M) :=
    ((measurePreserving_sub_right μ y).lintegral_comp hk).trans hkMass
  have hrow (x : E) : (∫⁻ y, K (x, y) ∂μ) = ENNReal.ofReal (c * M) := by
    have hpres : MeasurePreserving (fun y => x + -y) μ μ :=
      (measurePreserving_add_left μ x).comp μ.measurePreserving_neg
    simpa only [K, sub_eq_add_neg, hkMass] using hpres.lintegral_comp hk
  rw [pow_two]
  apply lintegral_norm_kernel_operator_le hK hf
    (Filter.Eventually.of_forall fun x => (hrow x).le) (Filter.Eventually.of_forall fun y => (hcol y).le)
  intro x y
  by_cases ha : a x y = 0
  · simp [ha]
  have hnorm : ‖R • (x - y)‖ = R * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hRp.le]
  have hlarge : ‖x - y‖ ≤ ‖R • (x - y)‖ := by
    rw [hnorm]
    exact le_mul_of_one_le_left (norm_nonneg _) hR
  have hfactor : 1 ≤ (R * δ)⁻¹ ^ N * ‖R • (x - y)‖ ^ N := by
    by_cases hN : N = 0
    · simp [hN]
    have hgap' : R * δ ≤ ‖R • (x - y)‖ := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (hgap x y hN ha) hRp.le
    rw [← mul_pow, ← one_pow (n := N)]
    apply pow_le_pow_left₀ zero_le_one
    exact (le_inv_mul_iff₀ (mul_pos hRp hδ)).mpr (by simpa using hgap')
  have hb : ‖a x y‖ ≤ c * (‖R • (x - y)‖ ^ N * (1 + ‖R • (x - y)‖ ^ m)) := by
    calc
      _ ≤ C * (1 + ‖x - y‖ ^ m) := hweight x y
      _ ≤ C * (1 + ‖R • (x - y)‖ ^ m) := by gcongr
      _ ≤ C * (1 + ‖R • (x - y)‖ ^ m) *
          ((R * δ)⁻¹ ^ N * ‖R • (x - y)‖ ^ N) := le_mul_of_one_le_right (by positivity) hfactor
      _ = _ := by dsimp [c]; ring
  rw [← ofReal_norm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hD.le,
    norm_smul, norm_mul, ← ofReal_norm]
  rw [← ENNReal.ofReal_mul (hknonneg (x - y))]
  apply ENNReal.ofReal_le_ofReal
  change D * (‖a x y‖ * ‖φ (R • (x - y))‖ * ‖f y‖) ≤
    D * (c * (‖R • (x - y)‖ ^ N * (1 + ‖R • (x - y)‖ ^ m) * ‖φ (R • (x - y))‖)) * ‖f y‖
  have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (norm_nonneg (φ (R • (x - y))))) (norm_nonneg (f y))) hD.le
  convert H using 1; ring

theorem separated_annular_smul_kernel_tail {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] [μ.IsNegInvariant] [μ.HasTemperateGrowth]
    (φ : 𝓢(E, ℂ)) {a : E → E → ℂ} {C δ R : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hR : 1 ≤ R)
    (N m : ℕ) (hgap : ∀ x y, a x y ≠ 0 → δ ≤ ‖x - y‖)
    (hweight : ∀ x y, ‖a x y‖ ≤ C * (1 + ‖x - y‖ ^ m))
    {f : E → F} (hf : Measurable f) :
    let M : ℝ := ∫ z, ‖z‖ ^ N * (1 + ‖z‖ ^ m) * ‖φ z‖ ∂μ
    (∫⁻ x, ‖∫ y, ((R ^ Module.finrank ℝ E : ℝ) : ℂ) •
        ((a x y * φ (R • (x - y))) • f y) ∂μ‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal (C * (R * δ)⁻¹ ^ N * M) ^ (2 : ℕ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂μ :=
  scaled_smul_kernel_schur_with_moment μ φ hC hδ hR N m (fun x y _ => hgap x y) hweight hf

theorem separated_annular_kernel_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [μ.IsNegInvariant] [μ.HasTemperateGrowth]
    (φ : 𝓢(E, ℂ)) {a : E → E → ℂ} {C δ R : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hR : 1 ≤ R)
    (N m : ℕ) (hgap : ∀ x y, a x y ≠ 0 → δ ≤ ‖x - y‖)
    (hweight : ∀ x y, ‖a x y‖ ≤ C * (1 + ‖x - y‖ ^ m))
    {f : E → ℂ} (hf : Measurable f) :
    let M : ℝ := ∫ z, ‖z‖ ^ N * (1 + ‖z‖ ^ m) * ‖φ z‖ ∂μ
    (∫⁻ x, ‖∫ y, ((R ^ Module.finrank ℝ E : ℝ) : ℂ) *
        ((a x y * φ (R • (x - y))) * f y) ∂μ‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal (C * (R * δ)⁻¹ ^ N * M) ^ (2 : ℕ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂μ :=
  separated_annular_smul_kernel_tail μ φ hC hδ hR N m hgap hweight hf

end NavierStokes
