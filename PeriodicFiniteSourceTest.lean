import SourcePayment
import FourierWavelengthPayment
import PeriodicInternalConvection

/-!
# Finite tests for the normalized periodic source

A finite two-frequency coefficient pairing is tested against the actual
gradient tensor in the normalized counting measure. The two gradient weights
and the mass of each frequency pair determine the test's normalization.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

abbrev PeriodicSourceIndex := (WaveVector × Fin 3) × (WaveVector × Fin 3)

private noncomputable abbrev sourceMeasure (scale : ℝ) : Measure PeriodicSourceIndex :=
  (normalizedFrequencyMeasure scale).prod (normalizedFrequencyMeasure scale)

private theorem sourceMeasure_singleton (scale : ℝ) (z : PeriodicSourceIndex) :
    sourceMeasure scale {z} = ENNReal.ofReal (scale⁻¹ ^ 3) ^ 2 := by
  have hs : ({z} : Set PeriodicSourceIndex) = {z.1} ×ˢ {z.2} := by
    ext ⟨x, y⟩
    simp [Prod.ext_iff]
  rw [hs, Measure.prod_prod]
  simp only [normalizedFrequencyMeasure, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, pow_two]

private noncomputable def periodicSourceTestDensity (scale : ℝ)
    (H : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) : ℂ :=
  (scale : ℂ) ^ 4 * (starRingEnd ℂ) (H z) /
    ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))

private noncomputable def finitePeriodicSourceTestDensity (scale : ℝ) (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) : PeriodicSourceIndex → ℂ :=
  (↑J : Set PeriodicSourceIndex).indicator (periodicSourceTestDensity scale H)

private theorem memLp_finitePeriodicSourceTestDensity (scale : ℝ) (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) : MemLp (finitePeriodicSourceTestDensity scale J H) 2 (sourceMeasure scale) := by
  classical
  let A := periodicSourceTestDensity scale H
  have h (i : PeriodicSourceIndex) : MemLp (({i} : Set PeriodicSourceIndex).indicator (fun _ => A i)) 2
      (sourceMeasure scale) := by
    apply memLp_indicator_const 2 (measurableSet_singleton i)
    exact Or.inr (by rw [sourceMeasure_singleton]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  refine MemLp.ae_eq ?_ (memLp_finset_sum J (fun i _ => h i))
  filter_upwards with z
  by_cases hz : z ∈ J
  · rw [Finset.sum_eq_single_of_mem z hz]
    · simp [finitePeriodicSourceTestDensity, hz, A]
    · intro i _ hi
      exact indicator_of_notMem (by simpa only [mem_singleton_iff] using hi.symm) _
  · rw [Finset.sum_eq_zero]
    · exact (indicator_of_notMem hz _).symm
    · intro i hi
      exact indicator_of_notMem (fun hzi => hz (by rw [mem_singleton_iff.mp hzi]; exact hi)) _

/-- The normalized test for a finite bilinear Fourier form. The conjugate in
    its density makes the Hilbert pairing linear in the source. -/
noncomputable def finitePeriodicSourceTest (scale : ℝ) (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) : Lp ℂ 2 (sourceMeasure scale) :=
  (memLp_finitePeriodicSourceTestDensity scale J H).toLp (finitePeriodicSourceTestDensity scale J H)

set_option maxHeartbeats 850000 in
/-- Exact transposition of a finite periodic bilinear form to the normalized
    two-frequency source. The finite support excludes the zero input modes. -/
theorem inner_finitePeriodicSourceTest_normalizedFourierSource {w : Space → Space} (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hp : PeriodicField w) {scale : ℝ} (hscale : 0 < scale) (J : Finset PeriodicSourceIndex)
    (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) (H : PeriodicSourceIndex → ℂ) :
    ⟪finitePeriodicSourceTest scale J H, normalizedFourierSource hw hp hscale⟫_ℂ =
      ∑ z ∈ J, velocityFourierCoeff w z.1.1 z.1.2 * velocityFourierCoeff w z.2.1 z.2.2 * H z := by
  let G := finitePeriodicSourceTest scale J H
  let F := normalizedFourierSource hw hp hscale
  let g := finitePeriodicSourceTestDensity scale J H
  let f := sourceTensor (normalizedGradientAmplitude scale w) (normalizedGradientAmplitude scale w)
  have hG : (G : PeriodicSourceIndex → ℂ) =ᶠ[ae (sourceMeasure scale)] g :=
    (memLp_finitePeriodicSourceTestDensity scale J H).coeFn_toLp
  have hAmp : Measurable (normalizedGradientAmplitude scale w) := measurable_of_countable _
  have hF : (F : PeriodicSourceIndex → ℂ) =ᶠ[ae (sourceMeasure scale)] f :=
    (sourceTensor_memLp hAmp hAmp (normalizedGradientAmplitude_memLp hw hp hscale)
      (normalizedGradientAmplitude_memLp hw hp hscale)).coeFn_toLp
  have hGF : (fun z => ⟪G z, F z⟫_ℂ) =ᶠ[ae (sourceMeasure scale)] fun z => (starRingEnd ℂ) (g z) * f z := by
    filter_upwards [hG, hF] with z hg hf
    rw [hg, hf, RCLike.inner_apply']
  have hI := (L2.integrable_inner (𝕜 := ℂ) G F).congr hGF
  have hIntegral : ⟪G, F⟫_ℂ = ∫ z, (starRingEnd ℂ) (g z) * f z ∂sourceMeasure scale :=
    (L2.inner_def G F).trans (integral_congr_ae hGF)
  change ⟪G, F⟫_ℂ = _
  rw [hIntegral, integral_countable hI]
  rw [tsum_eq_sum (s := J) (fun z hz => by
    change (sourceMeasure scale).real {z} • ((starRingEnd ℂ) (g z) * f z) = 0
    simp [g, finitePeriodicSourceTestDensity, Set.indicator_of_notMem (show z ∉ (↑J : Set PeriodicSourceIndex) from hz)])]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨h₁, h₂⟩ := hJ z hz
  have hω (k : WaveVector) (hk : k ≠ 0) : (frequencyMagnitude k : ℂ) ≠ 0 := by
    exact_mod_cast (show frequencyMagnitude k ≠ 0 from
      (mul_pos (by positivity : 0 < 2 * Real.pi) (Real.sqrt_pos.mpr (waveLengthSq_pos hk))).ne')
  have hsc : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hm : (sourceMeasure scale).real {z} = (scale⁻¹ ^ 3) ^ 2 := by
    rw [Measure.real, sourceMeasure_singleton, ENNReal.toReal_pow, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hscale.le) _)]
  rw [hm]
  calc
    _ = (((scale⁻¹ ^ 3) ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (g z) * f z) := Complex.real_smul
    _ = _ := by
      simp only [g, f, finitePeriodicSourceTestDensity, periodicSourceTestDensity,
        Set.indicator_of_mem (show z ∈ (↑J : Set PeriodicSourceIndex) from hz),
        sourceTensor, normalizedGradientAmplitude, gradientAmplitude, map_mul, map_div₀, map_pow, Complex.conj_ofReal,
        Complex.conj_conj, Complex.ofReal_pow, Complex.ofReal_inv]
      field_simp [hsc, hω _ h₁, hω _ h₂]

/-- The normalized test norm is the weighted square sum of its physical
    Fourier kernel. Each of the two input frequencies contributes one
    inverse gradient weight. -/
theorem norm_sq_finitePeriodicSourceTest {scale : ℝ} (hscale : 0 < scale) (J : Finset PeriodicSourceIndex)
    (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) (H : PeriodicSourceIndex → ℂ) :
    ‖finitePeriodicSourceTest scale J H‖ ^ 2 = scale ^ 2 * ∑ z ∈ J,
      ‖H z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2) := by
  let G := finitePeriodicSourceTest scale J H
  let g := finitePeriodicSourceTestDensity scale J H
  have hG : (G : PeriodicSourceIndex → ℂ) =ᶠ[ae (sourceMeasure scale)] g :=
    (memLp_finitePeriodicSourceTestDensity scale J H).coeFn_toLp
  have heq : (fun z => ⟪G z, G z⟫_ℂ) =ᶠ[ae (sourceMeasure scale)] fun z => (‖g z‖ ^ 2 : ℝ) := by
    filter_upwards [hG] with z hz
    rw [hz, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow ‖g z‖ 2).symm
  have hI := (L2.integrable_inner (𝕜 := ℂ) G G).congr heq
  have hInt : ⟪G, G⟫_ℂ = ∫ z, ((‖g z‖ ^ 2 : ℝ) : ℂ) ∂sourceMeasure scale :=
    (L2.inner_def G G).trans (integral_congr_ae heq)
  rw [integral_countable hI, tsum_eq_sum (s := J) (fun z hz => by
    simp [g, finitePeriodicSourceTestDensity, Set.indicator_of_notMem (show z ∉ (↑J : Set PeriodicSourceIndex) from hz)])] at hInt
  have hreal (x y : ℝ) : (x • (y : ℂ)).re = x * y := by
    calc
      _ = ((x : ℂ) * (y : ℂ)).re := congrArg Complex.re Complex.real_smul
      _ = _ := by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [inner_self_eq_norm_sq_to_K] at hInt
  have hInt' : ((‖G‖ ^ 2 : ℝ) : ℂ) = ∑ z ∈ J, (sourceMeasure scale).real {z} • ((‖g z‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofReal_pow ‖G‖ 2).trans hInt
  have hre : ‖G‖ ^ 2 = ∑ z ∈ J, (sourceMeasure scale).real {z} * ‖g z‖ ^ 2 := by
    simpa only [Complex.ofReal_re, Complex.re_sum, hreal] using congrArg Complex.re hInt'
  change ‖G‖ ^ 2 = _
  rw [hre, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hn₀, hn₁⟩ := hJ z hz
  have hω (k : WaveVector) (hk : k ≠ 0) : 0 < frequencyMagnitude k :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos hk))
  have hm : (sourceMeasure scale).real {z} = (scale⁻¹ ^ 3) ^ 2 := by
    rw [Measure.real, sourceMeasure_singleton, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hscale.le) _)]
  rw [hm]
  simp only [g, finitePeriodicSourceTestDensity, periodicSourceTestDensity,
    Set.indicator_of_mem (show z ∈ (↑J : Set PeriodicSourceIndex) from hz),
    norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale, Complex.norm_conj,
    abs_of_pos (hω _ hn₀), abs_of_pos (hω _ hn₁)]
  field_simp [hscale.ne', (hω _ hn₀).ne', (hω _ hn₁).ne']

/-- The squared Fourier kernel with one inverse gradient weight on each
    input. Real inversion assigns zero weight to a zero-frequency index. -/
noncomputable def periodicSourceKernelWeight (H : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) : ℝ :=
  ‖H z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)

private theorem periodicSourceKernelWeight_nonneg (H : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) :
    0 ≤ periodicSourceKernelWeight H z := by unfold periodicSourceKernelWeight; positivity

private theorem periodicSourceTestDensity_atom_sq {scale : ℝ} (hscale : 0 < scale)
    (H : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) :
    (scale⁻¹ ^ 3) ^ 2 * ‖periodicSourceTestDensity scale H z‖ ^ 2 = scale ^ 2 * periodicSourceKernelWeight H z := by
  simp only [periodicSourceTestDensity, periodicSourceKernelWeight, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hscale, Complex.norm_conj, div_pow, mul_pow, sq_abs]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
  have hs : scale⁻¹ ^ (3 * 2 : ℕ) * scale ^ (4 * 2 : ℕ) = scale ^ 2 := by
    change scale⁻¹ ^ 6 * scale ^ 8 = scale ^ 2
    field_simp [hscale.ne']
  rw [← pow_mul, ← pow_mul, hs, mul_assoc]

private theorem lintegral_periodicSourceTestDensity_sq {scale : ℝ} (hscale : 0 < scale)
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H)) :
    (∫⁻ z, ‖periodicSourceTestDensity scale H z‖ₑ ^ (2 : ℕ) ∂sourceMeasure scale) =
      ENNReal.ofReal (scale ^ 2 * ∑' z, periodicSourceKernelWeight H z) := by
  rw [lintegral_countable', ← hH.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
    (fun z => mul_nonneg (sq_nonneg _) (periodicSourceKernelWeight_nonneg H z)) (hH.mul_left _)]
  apply tsum_congr
  intro z
  have hm : 0 ≤ scale⁻¹ ^ 3 := by positivity
  rw [sourceMeasure_singleton, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow hm,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm (‖periodicSourceTestDensity scale H z‖ ^ 2),
    periodicSourceTestDensity_atom_sq hscale]

private theorem memLp_periodicSourceTestDensity {scale : ℝ} (hscale : 0 < scale)
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H)) :
    MemLp (periodicSourceTestDensity scale H) 2 (sourceMeasure scale) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mpr ?_⟩
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, lintegral_periodicSourceTestDensity_sq hscale H hH] using
    (ENNReal.ofReal_lt_top : ENNReal.ofReal (scale ^ 2 * ∑' z, periodicSourceKernelWeight H z) < ⊤)

/-- A square-summable two-frequency source test without an input truncation. -/
noncomputable def periodicSourceTest {scale : ℝ} (hscale : 0 < scale) (H : PeriodicSourceIndex → ℂ)
    (hH : Summable (periodicSourceKernelWeight H)) : Lp ℂ 2 (sourceMeasure scale) :=
  (memLp_periodicSourceTestDensity hscale H hH).toLp (periodicSourceTestDensity scale H)

theorem norm_sq_periodicSourceTest {scale : ℝ} (hscale : 0 < scale) (H : PeriodicSourceIndex → ℂ)
    (hH : Summable (periodicSourceKernelWeight H)) :
    ‖periodicSourceTest hscale H hH‖ ^ 2 = scale ^ 2 * ∑' z, periodicSourceKernelWeight H z := by
  unfold periodicSourceTest
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  rw [lintegral_periodicSourceTestDensity_sq hscale H hH, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (mul_nonneg (sq_nonneg _) (tsum_nonneg (periodicSourceKernelWeight_nonneg H))), ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) (tsum_nonneg (periodicSourceKernelWeight_nonneg H)))]

private noncomputable def offFiniteSourceKernel (J : Finset PeriodicSourceIndex) (H : PeriodicSourceIndex → ℂ) :
    PeriodicSourceIndex → ℂ := ((↑J : Set PeriodicSourceIndex)ᶜ).indicator H

private theorem weight_offFiniteSourceKernel (J : Finset PeriodicSourceIndex) (H : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) :
    periodicSourceKernelWeight (offFiniteSourceKernel J H) z = periodicSourceKernelWeight H z -
      (↑J : Set PeriodicSourceIndex).indicator (periodicSourceKernelWeight H) z := by
  by_cases hz : z ∈ J <;> simp [offFiniteSourceKernel, periodicSourceKernelWeight, hz]

private theorem summable_weight_offFiniteSourceKernel (J : Finset PeriodicSourceIndex) {H : PeriodicSourceIndex → ℂ}
    (hH : Summable (periodicSourceKernelWeight H)) : Summable (periodicSourceKernelWeight (offFiniteSourceKernel J H)) := by
  refine hH.of_nonneg_of_le (periodicSourceKernelWeight_nonneg _) fun z => ?_
  rw [weight_offFiniteSourceKernel]
  exact sub_le_self _ (Set.indicator_nonneg (fun i _ => periodicSourceKernelWeight_nonneg H i) _)

private theorem periodicSourceTest_sub_finite {scale : ℝ} (hscale : 0 < scale) (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H)) :
    periodicSourceTest hscale H hH - finitePeriodicSourceTest scale J H =
      periodicSourceTest hscale (offFiniteSourceKernel J H) (summable_weight_offFiniteSourceKernel J hH) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (periodicSourceTest hscale H hH) (finitePeriodicSourceTest scale J H),
    (memLp_periodicSourceTestDensity hscale H hH).coeFn_toLp, (memLp_finitePeriodicSourceTestDensity scale J H).coeFn_toLp,
    (memLp_periodicSourceTestDensity hscale _ (summable_weight_offFiniteSourceKernel J hH)).coeFn_toLp] with z hz hG hJ hR
  rw [hz]
  change periodicSourceTest hscale H hH z - finitePeriodicSourceTest scale J H z = _
  unfold periodicSourceTest finitePeriodicSourceTest
  rw [hG, hJ, hR]
  by_cases h : z ∈ J <;> simp [finitePeriodicSourceTestDensity, periodicSourceTestDensity, offFiniteSourceKernel, h]

private theorem norm_sq_periodicSourceTest_sub_finite {scale : ℝ} (hscale : 0 < scale) (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H)) :
    ‖periodicSourceTest hscale H hH - finitePeriodicSourceTest scale J H‖ ^ 2 =
      scale ^ 2 * ((∑' z, periodicSourceKernelWeight H z) - ∑ z ∈ J, periodicSourceKernelWeight H z) := by
  have hJ : Summable ((↑J : Set PeriodicSourceIndex).indicator (periodicSourceKernelWeight H)) :=
    summable_of_ne_finset_zero (fun z hz => indicator_of_notMem (show z ∉ (↑J : Set PeriodicSourceIndex) from hz) _)
  rw [periodicSourceTest_sub_finite, norm_sq_periodicSourceTest]
  congr 1
  calc
    _ = tsum (fun z => periodicSourceKernelWeight H z - (↑J : Set PeriodicSourceIndex).indicator (periodicSourceKernelWeight H) z) :=
      tsum_congr (weight_offFiniteSourceKernel J H)
    _ = _ := by
      rw [hH.tsum_sub hJ, tsum_eq_sum (s := J) (fun z hz => indicator_of_notMem (show z ∉ (↑J : Set PeriodicSourceIndex) from hz) _)]
      congr 1
      exact Finset.sum_congr rfl fun z hz => indicator_of_mem (show z ∈ (↑J : Set PeriodicSourceIndex) from hz) _

/-- Finite sections converge in the normalized source Hilbert space. -/
theorem tendsto_finitePeriodicSourceTest {scale : ℝ} (hscale : 0 < scale) (H : PeriodicSourceIndex → ℂ)
    (hH : Summable (periodicSourceKernelWeight H)) :
    Tendsto (fun J : Finset PeriodicSourceIndex => finitePeriodicSourceTest scale J H) atTop (𝓝 (periodicSourceTest hscale H hH)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S := ∑' z, periodicSourceKernelWeight H z
  have hsum : Tendsto (fun J : Finset PeriodicSourceIndex => ∑ z ∈ J, periodicSourceKernelWeight H z) atTop (𝓝 S) := hH.hasSum
  have hlim : Tendsto (fun J : Finset PeriodicSourceIndex =>
      scale ^ 2 * (S - ∑ z ∈ J, periodicSourceKernelWeight H z)) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using ((tendsto_const_nhds (x := S)).sub hsum).const_mul (scale ^ 2)
  filter_upwards [(tendsto_order.mp hlim).2 (ε ^ 2) (sq_pos_of_pos hε)] with J hJ
  rw [dist_eq_norm, norm_sub_rev]
  have h := (norm_sq_periodicSourceTest_sub_finite hscale J H hH).trans_lt hJ
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h

/-- A bilinear multiplier with one output derivative is bounded by the
    half-derivative norm of its test profile. The bound is independent of the
    number and sizes of the input modes. -/
theorem norm_sq_finitePeriodicSourceTest_le_output_profile {scale A : ℝ}
    (hscale : 0 < scale) (J : Finset PeriodicSourceIndex) (O : Finset WaveVector)
    (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) (hO : 0 ∉ O)
    (H : PeriodicSourceIndex → ℂ) (Z : WaveVector → ℝ)
    (houtput : ∀ z ∈ J, z.1.1 + z.2.1 ∈ O)
    (hH : ∀ z ∈ J, ‖H z‖ ≤ A * frequencyMagnitude (z.1.1 + z.2.1) * Z (z.1.1 + z.2.1)) :
    ‖finitePeriodicSourceTest scale J H‖ ^ 2 ≤
      360 * A ^ 2 * scale ^ 2 * ∑ k ∈ O, frequencyMagnitude k * Z k ^ 2 := by
  classical
  let D := J.image fun z => z.1.1
  let P : Finset (Fin 3 × Fin 3) := Finset.univ
  let e : PeriodicSourceIndex ↪ (WaveVector × (WaveVector × (Fin 3 × Fin 3))) :=
    ⟨fun z => (z.1.1 + z.2.1, z.1.1, z.1.2, z.2.2), by
      rintro ⟨⟨m, i⟩, ⟨n, j⟩⟩ ⟨⟨m', i'⟩, ⟨n', j'⟩⟩ h
      obtain ⟨hplus, hm, hi, hj⟩ := by simpa only [Prod.mk.injEq] using h
      subst m' i' j'
      rw [add_left_cancel hplus]⟩
  let W (k m : WaveVector) :=
    (A * frequencyMagnitude k * Z k) ^ 2 *
      ((frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹)
  let f (v : WaveVector × (WaveVector × (Fin 3 × Fin 3))) := W v.1 v.2.1
  have hf (v : WaveVector × (WaveVector × (Fin 3 × Fin 3))) : 0 ≤ f v := by
    dsimp only [f, W]
    positivity
  have hsub : J.map e ⊆ O ×ˢ (D ×ˢ P) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_product.mpr ⟨houtput z hz, Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩⟩
  have hterm : (∑ z ∈ J, ‖H z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)) ≤
      ∑ v ∈ J.map e, f v := by
    rw [Finset.sum_map]
    apply Finset.sum_le_sum
    intro z hz
    have hsub' : z.1.1 + z.2.1 - z.1.1 = z.2.1 := by abel
    change _ ≤ W (z.1.1 + z.2.1) z.1.1
    simp only [W, hsub', div_eq_mul_inv, mul_inv_rev]
    rw [mul_comm ((frequencyMagnitude z.2.1 ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hH z hz) 2) (by positivity)
  have hp : (P.card : ℝ) = 9 := by norm_num [P, Fintype.card_prod, Fintype.card_fin]
  have hsum (k : WaveVector) (hk : k ∈ O) :
      (∑ m ∈ D, ∑ _ij ∈ P, W k m) ≤ 360 * A ^ 2 * (frequencyMagnitude k * Z k ^ 2) := by
    have hk' : k ≠ 0 := fun h => hO (h ▸ hk)
    have hω : frequencyMagnitude k ≠ 0 :=
      (mul_pos (by positivity : 0 < 2 * Real.pi) (Real.sqrt_pos.mpr (waveLengthSq_pos hk'))).ne'
    simp only [Finset.sum_const, nsmul_eq_mul, hp, W, ← Finset.mul_sum]
    calc
      _ ≤ 9 * ((A * frequencyMagnitude k * Z k) ^ 2 * (40 / frequencyMagnitude k)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_inv_frequency_sq_convolution_le D hk') (sq_nonneg _)) (by norm_num)
      _ = _ := by field_simp [hω]; ring
  rw [norm_sq_finitePeriodicSourceTest hscale J hJ H]
  calc
    _ ≤ scale ^ 2 * (∑ v ∈ J.map e, f v) := mul_le_mul_of_nonneg_left hterm (sq_nonneg _)
    _ ≤ scale ^ 2 * (∑ v ∈ O ×ˢ (D ×ˢ P), f v) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hf v)) (sq_nonneg _)
    _ = scale ^ 2 * (∑ k ∈ O, ∑ m ∈ D, ∑ _ij ∈ P, W k m) := by
      rw [Finset.sum_product]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_product D P _
    _ ≤ scale ^ 2 * (∑ k ∈ O, 360 * A ^ 2 * (frequencyMagnitude k * Z k ^ 2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

private def convectionPairEmbedding : ((WaveVector × WaveVector) × (Fin 3 × Fin 3)) ↪ PeriodicSourceIndex :=
  ⟨fun x => ((x.1.2, x.2.1), (x.1.1 - x.1.2, x.2.2)), by
    rintro ⟨⟨k, m⟩, ⟨i, j⟩⟩ ⟨⟨k', m'⟩, ⟨i', j'⟩⟩ h
    obtain ⟨hm, hi, hn, hj⟩ := by
      simpa only [Prod.mk.injEq, and_assoc] using h
    subst m' i' j'
    have hk : k = k' := by
      calc
        k = (k - m) + m := (sub_add_cancel _ _).symm
        _ = (k' - m) + m := congrArg (· + m) hn
        _ = k' := sub_add_cancel _ _
    rw [hk]⟩

private def convectionPairs (D O : Finset WaveVector) : Finset PeriodicSourceIndex :=
  (((O ×ˢ D).filter fun km => km.1 - km.2 ∈ D) ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).map
    convectionPairEmbedding

private theorem mem_convectionPairs {D O : Finset WaveVector} {z : PeriodicSourceIndex}
    (hz : z ∈ convectionPairs D O) : z.1.1 ∈ D ∧ z.2.1 ∈ D ∧ z.1.1 + z.2.1 ∈ O := by
  obtain ⟨⟨⟨k, m⟩, i, j⟩, hx, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hkm, _⟩ := Finset.mem_product.mp hx
  obtain ⟨hprod, hn⟩ := Finset.mem_filter.mp hkm
  obtain ⟨hk, hm⟩ := Finset.mem_product.mp hprod
  exact ⟨hm, hn, by simpa only [convectionPairEmbedding, Function.Embedding.coeFn_mk, add_sub_cancel] using hk⟩

private theorem mem_convectionPairs_iff {D O : Finset WaveVector} {z : PeriodicSourceIndex} :
    z ∈ convectionPairs D O ↔ z.1.1 ∈ D ∧ z.2.1 ∈ D ∧ z.1.1 + z.2.1 ∈ O := by
  refine ⟨mem_convectionPairs, ?_⟩
  intro ⟨hm, hn, hk⟩
  have hsub : z.1.1 + z.2.1 - z.1.1 = z.2.1 := by abel
  refine Finset.mem_map.mpr ⟨((z.1.1 + z.2.1, z.1.1), (z.1.2, z.2.2)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, hm⟩, hsub.symm ▸ hn⟩,
      Finset.mem_univ _⟩
  · simp only [convectionPairEmbedding, Function.Embedding.coeFn_mk, hsub]

private noncomputable def convectionSourceKernel (v : WaveVector → ComplexVelocity) (z : PeriodicSourceIndex) : ℂ :=
  let k := z.1.1 + z.2.1
  frequencyUnit * (k z.1.2 : ℂ) * (starRingEnd ℂ) (v k z.2.2)

private theorem norm_convectionSourceKernel_le (v : WaveVector → ComplexVelocity) (z : PeriodicSourceIndex) :
    ‖convectionSourceKernel v z‖ ≤ 1 * frequencyMagnitude (z.1.1 + z.2.1) * ‖v (z.1.1 + z.2.1)‖ := by
  let k := z.1.1 + z.2.1
  change ‖frequencyUnit * (k z.1.2 : ℂ) * (starRingEnd ℂ) (v k z.2.2)‖ ≤ _
  simp only [norm_mul, norm_frequencyUnit, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_conj, one_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (wave_coordinate_le k z.1.2) (by positivity))
    (norm_le_pi_norm (v k) z.2.2) (norm_nonneg _) (frequencyMagnitude_nonneg _)

/-- The source test for projected convection on finite input and output
    Fourier sections, with its spatial derivative on the output mode. -/
noncomputable def periodicConvectionSourceTest (scale : ℝ) (D O : Finset WaveVector)
    (v : WaveVector → ComplexVelocity) : Lp ℂ 2 (sourceMeasure scale) :=
  finitePeriodicSourceTest scale (convectionPairs D O) (convectionSourceKernel v)

theorem norm_sq_periodicConvectionSourceTest_le {scale : ℝ} (hscale : 0 < scale)
    (D O : Finset WaveVector) (hD : 0 ∉ D) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity) :
    ‖periodicConvectionSourceTest scale D O v‖ ^ 2 ≤
      360 * scale ^ 2 * ∑ k ∈ O, frequencyMagnitude k * ‖v k‖ ^ 2 := by
  have hJ z (hz : z ∈ convectionPairs D O) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 :=
    ⟨fun h => hD (h ▸ (mem_convectionPairs hz).1), fun h => hD (h ▸ (mem_convectionPairs hz).2.1)⟩
  simpa only [periodicConvectionSourceTest, one_pow, mul_one] using
    norm_sq_finitePeriodicSourceTest_le_output_profile hscale (convectionPairs D O) O hJ hO
      (convectionSourceKernel v) (fun k => ‖v k‖)
      (fun _ hz => (mem_convectionPairs hz).2.2) (fun z _ => norm_convectionSourceKernel_le v z)

/-- On a fixed normalized output band, only the normalized squared profile
    norm enters the convection test bound. -/
theorem norm_sq_periodicConvectionSourceTest_le_of_output_band {scale R B : ℝ}
    (hscale : 0 < scale) (hR : 0 ≤ R) (D O : Finset WaveVector) (hD : 0 ∉ D) (hO : 0 ∉ O)
    (v : WaveVector → ComplexVelocity) (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) :
    ‖periodicConvectionSourceTest scale D O v‖ ^ 2 ≤ 360 * R * B ^ 2 := by
  calc
    _ ≤ 360 * scale ^ 2 * ∑ k ∈ O, frequencyMagnitude k * ‖v k‖ ^ 2 :=
      norm_sq_periodicConvectionSourceTest_le hscale D O hD hO v
    _ ≤ 360 * scale ^ 2 * ∑ k ∈ O, R * scale * ‖v k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (hband k hk) (sq_nonneg _)) (by positivity)
    _ = 360 * R * (scale ^ 3 * ∑ k ∈ O, ‖v k‖ ^ 2) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

/-- The coefficient kernel of convection tested on the output band,
    extended by zero when the sum of the input frequencies is off band. -/
noncomputable def fullConvectionSourceKernel (O : Finset WaveVector) (v : WaveVector → ComplexVelocity) :
    PeriodicSourceIndex → ℂ :=
  {z : PeriodicSourceIndex | z.1.1 + z.2.1 ∈ O}.indicator (convectionSourceKernel v)

private theorem sum_weight_fullConvectionSourceKernel_le (J : Finset PeriodicSourceIndex)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity) :
    (∑ z ∈ J, periodicSourceKernelWeight (fullConvectionSourceKernel O v) z) ≤
      360 * ∑ k ∈ O, frequencyMagnitude k * ‖v k‖ ^ 2 := by
  classical
  let J' := J.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.1.1 + z.2.1 ∈ O
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J') : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.1.1 + z.2.1 ∈ O :=
    (Finset.mem_filter.mp hz).2
  have h := norm_sq_finitePeriodicSourceTest_le_output_profile (scale := 1) (by norm_num) J' O
    (fun z hz => ⟨(hJ z hz).1, (hJ z hz).2.1⟩) hO (convectionSourceKernel v) (fun k => ‖v k‖)
    (fun z hz => (hJ z hz).2.2) (fun z _ => norm_convectionSourceKernel_le v z)
  rw [norm_sq_finitePeriodicSourceTest (by norm_num) J' (fun z hz => ⟨(hJ z hz).1, (hJ z hz).2.1⟩)] at h
  have heq : (∑ z ∈ J, periodicSourceKernelWeight (fullConvectionSourceKernel O v) z) =
      ∑ z ∈ J', periodicSourceKernelWeight (convectionSourceKernel v) z := by
    rw [show J' = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hm : z.1.1 = 0 <;> by_cases hn : z.2.1 = 0 <;> by_cases hk : z.1.1 + z.2.1 ∈ O <;>
      simp [periodicSourceKernelWeight, fullConvectionSourceKernel, hm, hn, hk, frequencyMagnitude]
  rw [heq]
  simpa only [periodicSourceKernelWeight, one_pow, mul_one, one_mul] using h

private theorem summable_weight_fullConvectionSourceKernel (O : Finset WaveVector) (hO : 0 ∉ O)
    (v : WaveVector → ComplexVelocity) : Summable (periodicSourceKernelWeight (fullConvectionSourceKernel O v)) :=
  summable_of_sum_le (periodicSourceKernelWeight_nonneg _) fun J => sum_weight_fullConvectionSourceKernel_le J O hO v

/-- The actual normalized test of the full periodic convection. The output
    test is band limited and both input lattices are unrestricted. -/
noncomputable def periodicFullConvectionSourceTest {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity) : Lp ℂ 2 (sourceMeasure scale) :=
  periodicSourceTest hscale (fullConvectionSourceKernel O v) (summable_weight_fullConvectionSourceKernel O hO v)

theorem norm_sq_periodicFullConvectionSourceTest_le {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity) :
    ‖periodicFullConvectionSourceTest hscale O hO v‖ ^ 2 ≤
      360 * scale ^ 2 * ∑ k ∈ O, frequencyMagnitude k * ‖v k‖ ^ 2 := by
  rw [periodicFullConvectionSourceTest, norm_sq_periodicSourceTest]
  exact (mul_le_mul_of_nonneg_left ((summable_weight_fullConvectionSourceKernel O hO v).tsum_le_of_sum_le
    (fun J => sum_weight_fullConvectionSourceKernel_le J O hO v)) (sq_nonneg _)).trans_eq (by ring)

theorem norm_sq_periodicFullConvectionSourceTest_scale {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity) :
    ‖periodicFullConvectionSourceTest hscale O hO v‖ ^ 2 =
      scale ^ 2 * ‖periodicFullConvectionSourceTest (scale := 1) zero_lt_one O hO v‖ ^ 2 := by
  simp only [periodicFullConvectionSourceTest, norm_sq_periodicSourceTest, one_pow, one_mul]

theorem norm_sq_periodicFullConvectionSourceTest_le_of_output_band {scale R B : ℝ}
    (hscale : 0 < scale) (hR : 0 ≤ R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (v : WaveVector → ComplexVelocity) (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) :
    ‖periodicFullConvectionSourceTest hscale O hO v‖ ^ 2 ≤ 360 * R * B ^ 2 := by
  calc
    _ ≤ 360 * scale ^ 2 * ∑ k ∈ O, frequencyMagnitude k * ‖v k‖ ^ 2 :=
      norm_sq_periodicFullConvectionSourceTest_le hscale O hO v
    _ ≤ 360 * scale ^ 2 * ∑ k ∈ O, R * scale * ‖v k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (hband k hk) (sq_nonneg _)) (by positivity)
    _ = 360 * R * (scale ^ 3 * ∑ k ∈ O, ‖v k‖ ^ 2) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

theorem periodicFullConvectionSourceTest_sub {scale : ℝ} (hscale : 0 < scale) (O : Finset WaveVector) (hO : 0 ∉ O)
    (v w : WaveVector → ComplexVelocity) :
    periodicFullConvectionSourceTest hscale O hO (v - w) =
      periodicFullConvectionSourceTest hscale O hO v - periodicFullConvectionSourceTest hscale O hO w := by
  unfold periodicFullConvectionSourceTest periodicSourceTest
  apply Lp.ext
  let K := fullConvectionSourceKernel O
  let h (x : WaveVector → ComplexVelocity) :=
    memLp_periodicSourceTestDensity hscale (K x) (summable_weight_fullConvectionSourceKernel O hO x)
  filter_upwards [(h (v - w)).coeFn_toLp, (h v).coeFn_toLp, (h w).coeFn_toLp,
    Lp.coeFn_sub ((h v).toLp _) ((h w).toLp _)] with z h₁ h₂ h₃ h₄
  change ((h (v - w)).toLp _) z = (((h v).toLp _) - ((h w).toLp _)) z
  rw [h₁, h₄]
  change _ = ((h v).toLp _) z - ((h w).toLp _) z
  rw [h₂, h₃]
  by_cases hz : z.1.1 + z.2.1 ∈ O
  · simp only [K, fullConvectionSourceKernel, periodicSourceTestDensity, indicator_of_mem (show z ∈ {z | z.1.1 + z.2.1 ∈ O} from hz),
      convectionSourceKernel, Pi.sub_apply, map_sub, map_mul, Complex.conj_conj, div_eq_mul_inv]
    ring
  · simp [K, fullConvectionSourceKernel, periodicSourceTestDensity, hz]

theorem periodicFullConvectionSourceTest_smul {scale : ℝ} (hscale : 0 < scale) (O : Finset WaveVector) (hO : 0 ∉ O)
    (a : ℂ) (v : WaveVector → ComplexVelocity) :
    periodicFullConvectionSourceTest hscale O hO (a • v) = a • periodicFullConvectionSourceTest hscale O hO v := by
  unfold periodicFullConvectionSourceTest periodicSourceTest
  apply Lp.ext
  let K := fullConvectionSourceKernel O
  let h (x : WaveVector → ComplexVelocity) :=
    memLp_periodicSourceTestDensity hscale (K x) (summable_weight_fullConvectionSourceKernel O hO x)
  filter_upwards [(h (a • v)).coeFn_toLp, (h v).coeFn_toLp, Lp.coeFn_smul a ((h v).toLp _)] with z h₁ h₂ h₃
  change ((h (a • v)).toLp _) z = (a • (h v).toLp _ : Lp ℂ 2 (sourceMeasure scale)) z
  rw [h₁, h₃]
  change _ = a * ((h v).toLp _) z
  rw [h₂]
  by_cases hz : z.1.1 + z.2.1 ∈ O
  · simp only [K, fullConvectionSourceKernel, periodicSourceTestDensity, indicator_of_mem (show z ∈ {z | z.1.1 + z.2.1 ∈ O} from hz),
      convectionSourceKernel, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj, div_eq_mul_inv]
    ring
  · simp [K, fullConvectionSourceKernel, periodicSourceTestDensity, hz]

theorem continuousOn_periodicFullConvectionSourceTest {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) {I : Set ℝ} {v : ℝ → WaveVector → ComplexVelocity}
    (hv : ∀ k ∈ O, ContinuousOn (fun t => v t k) I) :
    ContinuousOn (fun t => periodicFullConvectionSourceTest hscale O hO (v t)) I := by
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim : Tendsto (fun s => 360 * scale ^ 2 * ∑ k ∈ O, frequencyMagnitude k * ‖v s k - v t k‖ ^ 2)
      (𝓝[I] t) (𝓝 0) := by
    have h (k : WaveVector) (hk : k ∈ O) : Tendsto (fun s => frequencyMagnitude k * ‖v s k - v t k‖ ^ 2)
        (𝓝[I] t) (𝓝 0) := by
      have hc : Tendsto (fun s => v s k) (𝓝[I] t) (𝓝 (v t k)) := hv k hk t ht
      have hd : Tendsto (fun s => v s k - v t k) (𝓝[I] t) (𝓝 0) := by
        simpa only [sub_self] using hc.sub (tendsto_const_nhds (x := v t k))
      simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        (hd.norm.pow 2).const_mul (frequencyMagnitude k)
    simpa only [Finset.sum_const_zero, mul_zero] using (tendsto_finset_sum O h).const_mul (360 * scale ^ 2)
  filter_upwards [(tendsto_order.mp hlim).2 (ε ^ 2) (sq_pos_of_pos hε)] with s hs
  rw [dist_eq_norm, ← periodicFullConvectionSourceTest_sub]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((norm_sq_periodicFullConvectionSourceTest_le hscale O hO (v s - v t)).trans_lt hs)

private theorem finitePeriodicSourceTest_fullConvectionSourceKernel_eq (scale : ℝ)
    (D O : Finset WaveVector) (v : WaveVector → ComplexVelocity) :
    let E := D.product (Finset.univ : Finset (Fin 3))
    finitePeriodicSourceTest scale (E.product E) (fullConvectionSourceKernel O v) =
      periodicConvectionSourceTest scale (D.erase 0) O v := by
  intro E
  unfold periodicConvectionSourceTest finitePeriodicSourceTest
  apply Lp.ext
  filter_upwards [(memLp_finitePeriodicSourceTestDensity scale (E.product E) (fullConvectionSourceKernel O v)).coeFn_toLp,
    (memLp_finitePeriodicSourceTestDensity scale (convectionPairs (D.erase 0) O) (convectionSourceKernel v)).coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂]
  have hmem : z ∈ E.product E ↔ z.1.1 ∈ D ∧ z.2.1 ∈ D := by simp [E]
  simp only [finitePeriodicSourceTestDensity, Set.indicator_apply, Finset.mem_coe, hmem, mem_convectionPairs_iff, Finset.mem_erase]
  by_cases hm : z.1.1 ∈ D <;> by_cases hn : z.2.1 ∈ D <;>
    by_cases hm₀ : z.1.1 = 0 <;> by_cases hn₀ : z.2.1 = 0 <;> by_cases hk : z.1.1 + z.2.1 ∈ O <;>
      simp [hm, hn, hm₀, hn₀, hk, periodicSourceTestDensity, fullConvectionSourceKernel, frequencyMagnitude]

theorem tendsto_periodicConvectionSourceTest {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity) :
    Tendsto (fun D : Finset WaveVector => periodicConvectionSourceTest scale (D.erase 0) O v) atTop
      (𝓝 (periodicFullConvectionSourceTest hscale O hO v)) := by
  let J (D : Finset WaveVector) : Finset PeriodicSourceIndex :=
    (D.product (Finset.univ : Finset (Fin 3))).product (D.product (Finset.univ : Finset (Fin 3)))
  have hJ : Tendsto J atTop atTop := by
    apply tendsto_atTop.mpr
    intro F
    let D := F.image (fun z => z.1.1) ∪ F.image (fun z => z.2.1)
    filter_upwards [eventually_ge_atTop D] with E hE
    intro z hz
    have h₀ : z.1.1 ∈ D := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
    have h₁ : z.2.1 ∈ D := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    simpa [J] using And.intro (hE h₀) (hE h₁)
  have h := (tendsto_finitePeriodicSourceTest hscale _ (summable_weight_fullConvectionSourceKernel O hO v)).comp hJ
  have heq : (fun D => finitePeriodicSourceTest scale (J D) (fullConvectionSourceKernel O v)) =
      (fun D => periodicConvectionSourceTest scale (D.erase 0) O v) := by
    funext D
    exact finitePeriodicSourceTest_fullConvectionSourceKernel_eq scale D O v
  change Tendsto (fun D => finitePeriodicSourceTest scale (J D) (fullConvectionSourceKernel O v)) atTop
    (𝓝 (periodicFullConvectionSourceTest hscale O hO v)) at h
  rwa [heq] at h

private theorem sum_convectionSourceKernel_eq_convection (D O : Finset WaveVector)
    (a v : WaveVector → ComplexVelocity) (ha : ∀ k ∉ D, a k = 0)
    (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    (∑ z ∈ convectionPairs D O, a z.1.1 z.1.2 * a z.2.1 z.2.2 * convectionSourceKernel v z) =
      ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection a a k i)⟫_ℂ := by
  rw [inner_periodicModeSynthesis_projectedConvection_eq_sum D O a a v ha hv]
  let f (x : (WaveVector × WaveVector) × (Fin 3 × Fin 3)) :=
    a x.1.2 x.2.1 * a (x.1.1 - x.1.2) x.2.2 *
      (frequencyUnit * (x.1.1 x.2.1 : ℂ) * (starRingEnd ℂ) (v x.1.1 x.2.2))
  let P : Finset (Fin 3 × Fin 3) := Finset.univ
  unfold convectionPairs
  rw [Finset.sum_map]
  calc
    _ = ∑ x ∈ ((O ×ˢ D).filter fun km => km.1 - km.2 ∈ D) ×ˢ P, f x := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [convectionPairEmbedding, Function.Embedding.coeFn_mk, convectionSourceKernel,
        add_sub_cancel, f]
    _ = ∑ x ∈ (O ×ˢ D) ×ˢ P, f x := by
      simp only [Finset.sum_product, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : k - m ∈ D
      · rw [if_pos h]
      · simp [h, f, ha _ h]
    _ = _ := by
      simp only [P, Finset.sum_product, f]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.univ_product_univ, Finset.sum_product, waveDot]
      simp only [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The padded kernel evaluates the finite convection pairing for arbitrary
    Fourier amplitudes supported on the input section. -/
theorem sum_fullConvectionSourceKernel_eq_convection (D O : Finset WaveVector)
    (a v : WaveVector → ComplexVelocity) (ha : ∀ k ∉ D, a k = 0)
    (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let J := (D.product (Finset.univ : Finset (Fin 3))).product (D.product (Finset.univ : Finset (Fin 3)))
    (∑ z ∈ J, a z.1.1 z.1.2 * a z.2.1 z.2.2 * fullConvectionSourceKernel O v z) =
      ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection a a k i)⟫_ℂ := by
  classical
  intro J
  have hJ : convectionPairs D O = J.filter (fun z => z.1.1 + z.2.1 ∈ O) := by
    ext z
    rcases z with ⟨⟨k, i⟩, ⟨l, j⟩⟩
    simp [mem_convectionPairs_iff, J, and_assoc]
  rw [← sum_convectionSourceKernel_eq_convection D O a v ha hv, hJ, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.1.1 + z.2.1 ∈ O <;> simp [fullConvectionSourceKernel, hz]

/-- The padded kernel satisfies the same weighted estimate on any finite
    source support whose inputs have nonzero frequencies. -/
theorem norm_sq_finitePeriodicSourceTest_fullConvectionSourceKernel_le {scale : ℝ}
    (hscale : 0 < scale) (J : Finset PeriodicSourceIndex) (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity) :
    ‖finitePeriodicSourceTest scale J (fullConvectionSourceKernel O v)‖ ^ 2 ≤
      360 * scale ^ 2 * ∑ k ∈ O, frequencyMagnitude k * ‖v k‖ ^ 2 := by
  rw [norm_sq_finitePeriodicSourceTest hscale J hJ]
  exact (mul_le_mul_of_nonneg_left (sum_weight_fullConvectionSourceKernel_le J O hO v) (sq_nonneg _)).trans_eq
    (by ring)

/-- Pairing with the normalized source recovers the solenoidal projection
    of the finite convection form, even when the two Fourier sections differ. -/
theorem inner_periodicConvectionSourceTest_normalizedFourierSource {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u) {scale : ℝ} (hscale : 0 < scale)
    (D O : Finset WaveVector) (hD : 0 ∉ D) (v : WaveVector → ComplexVelocity)
    (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let a (k : WaveVector) := if k ∈ D then velocityFourierCoeff u k else 0
    ⟪periodicConvectionSourceTest scale D O v, normalizedFourierSource hu hper hscale⟫_ℂ =
      ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection a a k i)⟫_ℂ := by
  intro a
  have hJ z (hz : z ∈ convectionPairs D O) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 :=
    ⟨fun h => hD (h ▸ (mem_convectionPairs hz).1), fun h => hD (h ▸ (mem_convectionPairs hz).2.1)⟩
  rw [periodicConvectionSourceTest, inner_finitePeriodicSourceTest_normalizedFourierSource hu hper hscale _ hJ,
    ← sum_convectionSourceKernel_eq_convection D O a v (fun k hk => if_neg hk) hv]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [a, if_pos (mem_convectionPairs hz).1, if_pos (mem_convectionPairs hz).2.1]

private theorem tendsto_projectedConvection_restrict (c : WaveVector → ComplexVelocity)
    (hc : Summable fun k => ‖c k‖) (k : WaveVector) :
    let cut (D : Finset WaveVector) (m : WaveVector) := if m ∈ D then c m else 0
    Tendsto (fun D => fullProjectedConvection (cut D) (cut D) k) atTop (𝓝 (fullProjectedConvection c c k)) := by
  intro cut
  let E (D : Finset WaveVector) := D.filter (fun m => k - m ∈ D)
  have hE : Tendsto E atTop atTop := by
    apply tendsto_atTop.mpr
    intro S
    filter_upwards [eventually_ge_atTop (S ∪ S.image (k - ·))] with D hD
    exact fun m hm => Finset.mem_filter.mpr
      ⟨hD (Finset.mem_union_left _ hm), hD (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))⟩
  have hcut (D : Finset WaveVector) : fullProjectedConvection (cut D) (cut D) k =
      lerayMode k (frequencyUnit • ∑ m ∈ E D, convectionSummand k c c m) := by
    unfold fullProjectedConvection
    rw [tsum_eq_sum (s := E D)]
    · congr 2
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨h₀, h₁⟩ := Finset.mem_filter.mp hm
      simp only [convectionSummand, cut, if_pos h₀, if_pos h₁]
    · intro m hm
      by_cases h : m ∈ D
      · have h' : k - m ∉ D := fun h' => hm (Finset.mem_filter.mpr ⟨h, h'⟩)
        simp [convectionSummand, cut, h']
      · simp [convectionSummand, cut, h]
  have hs := (summable_norm_convectionSummand hc hc k).of_norm.hasSum
  have hsum : Tendsto (fun D => ∑ m ∈ E D, convectionSummand k c c m) atTop
      (𝓝 (∑' m, convectionSummand k c c m)) := hs.comp hE
  have hlim : Tendsto (fun D => lerayModeCLM k (frequencyUnit • ∑ m ∈ E D, convectionSummand k c c m))
      atTop (𝓝 (lerayModeCLM k (frequencyUnit • ∑' m, convectionSummand k c c m))) :=
    (lerayModeCLM k).continuous.continuousAt.tendsto.comp (tendsto_const_nhds.smul hsum)
  simp_rw [hcut]
  simpa only [fullProjectedConvection, lerayModeCLM_apply] using hlim

/-- Exact transposition for the quadratic term of the full periodic flow.
    Both sides are strong limits of the same finite-section pairing. -/
theorem inner_periodicFullConvectionSourceTest_normalizedFourierSource {u : Space → Space}
    (hu : SmoothPeriodicSolenoidal u) (hmean : velocityFourierCoeff u 0 = 0)
    {scale : ℝ} (hscale : 0 < scale) (O : Finset WaveVector) (hO : 0 ∉ O)
    (v : WaveVector → ComplexVelocity) (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let c := velocityFourierCoeff u
    ⟪periodicFullConvectionSourceTest hscale O hO v, normalizedFourierSource hu.1 hu.2.1 hscale⟫_ℂ =
      ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection c c k i)⟫_ℂ := by
  intro c
  let cut (D : Finset WaveVector) (m : WaveVector) := if m ∈ D then c m else 0
  let P (a : WaveVector → ComplexVelocity) := ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
    periodicModeSynthesis O (fun k => fullProjectedConvection a a k i)⟫_ℂ
  have hc : Summable fun k => ‖c k‖ := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  have hP : Tendsto (fun D => P (cut D)) atTop (𝓝 (P c)) := by
    simp only [P, inner_periodicModeSynthesis_eq_modePairing]
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro k _
    exact tendsto_const_nhds.mul ((continuous_apply i).continuousAt.tendsto.comp
      (tendsto_projectedConvection_restrict c hc k))
  have heq (D : Finset WaveVector) :
      ⟪periodicConvectionSourceTest scale (D.erase 0) O v, normalizedFourierSource hu.1 hu.2.1 hscale⟫_ℂ = P (cut D) := by
    have hD : (0 : WaveVector) ∉ D.erase 0 := Finset.notMem_erase _ _
    have hcut : cut (D.erase 0) = cut D := by
      funext m
      by_cases h : m = 0
      · subst m
        simp [cut, c, hmean]
      · simp [cut, Finset.mem_erase, h]
    have h := inner_periodicConvectionSourceTest_normalizedFourierSource hu.1 hu.2.1 hscale (D.erase 0) O hD v hv
    change ⟪periodicConvectionSourceTest scale (D.erase 0) O v, normalizedFourierSource hu.1 hu.2.1 hscale⟫_ℂ =
      P (cut (D.erase 0)) at h
    exact h.trans (congrArg P hcut)
  have hlim := (tendsto_periodicConvectionSourceTest hscale O hO v).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := normalizedFourierSource hu.1 hu.2.1 hscale))
  simp_rw [heq] at hlim
  exact tendsto_nhds_unique hlim hP

/-- The corresponding exact pairing at any regular slice of a solution. -/
theorem SolvesOn.inner_periodicFullConvectionSourceTest_normalizedFourierSourceAt
    {T ν scale origin τ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity) (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    ⟪periodicFullConvectionSourceTest hscale O hO v, normalizedFourierSourceAt hu hscale origin τ⟫_ℂ =
      ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection c c k i)⟫_ℂ := by
  intro c
  rw [normalizedFourierSourceAt, dif_pos ht]
  exact inner_periodicFullConvectionSourceTest_normalizedFourierSource (hu.smoothPeriodicSolenoidal_slice ht)
    ((hu.velocityFourierCoeff_zero_eq_initial hν ht).trans hmean) hscale O hO v hv

/-- The band-limited source estimate for the full quadratic term. -/
theorem norm_projectedConvection_pairing_le_normalizedFourierSource {u : Space → Space}
    (hu : SmoothPeriodicSolenoidal u) (hmean : velocityFourierCoeff u 0 = 0)
    {scale R B : ℝ} (hscale : 0 < scale) (hR : 0 ≤ R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (v : WaveVector → ComplexVelocity) (hv : ∀ k ∈ O, waveDot k (v k) = 0)
    (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) (hprofile : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) :
    let c := velocityFourierCoeff u
    ‖∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
      periodicModeSynthesis O (fun k => fullProjectedConvection c c k i)⟫_ℂ‖ ≤
      Real.sqrt (360 * R * B ^ 2) * ‖normalizedFourierSource hu.1 hu.2.1 hscale‖ := by
  intro c
  rw [← inner_periodicFullConvectionSourceTest_normalizedFourierSource hu hmean hscale O hO v hv]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt
    (norm_sq_periodicFullConvectionSourceTest_le_of_output_band hscale hR O hO v hband hprofile))

/-- The band detector obeys the exact tested Fourier equation at each regular
    time. The linear term and the full projected convection enter separately. -/
theorem SolvesOn.hasDerivWithinAt_fixedBand_pairing {T ν r : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (O : Finset WaveVector) (v : WaveVector → ComplexVelocity) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let P (a : WaveVector → ComplexVelocity) := ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
      periodicModeSynthesis O (fun k => a k i)⟫_ℂ
    HasDerivWithinAt (fun t => P (c t))
      (-P (fun k => fullProjectedConvection (c r) (c r) k) - P (fun k => (viscousRate ν k : ℂ) • c r k)) (Ici r) r := by
  intro c P
  have hsplit : P (fourierRhs ν (c r)) =
      -P (fun k => fullProjectedConvection (c r) (c r) k) - P (fun k => (viscousRate ν k : ℂ) • c r k) := by
    simp only [P, inner_periodicModeSynthesis_eq_modePairing, fourierRhs, Pi.sub_apply, Pi.neg_apply,
      mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [← hsplit]
  simp only [P, inner_periodicModeSynthesis_eq_modePairing]
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro k _
  have hmode := hu.hasDerivWithinAt_velocityFourierCoeff hν hr k
  let L : ComplexVelocity →L[ℝ] ℂ := ContinuousLinearMap.proj i
  exact (L.hasFDerivAt.comp_hasDerivWithinAt r hmode).const_mul ((starRingEnd ℂ) (v k i))

/-- A fixed band detector either retains half its opening value or its first
    drop charges the signed work of the full projected convection. -/
theorem SolvesOn.fixedBand_residence_or_convection_charge {T ν r s b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (hb : 0 < b)
    (O : Finset WaveVector) (v : WaveVector → ComplexVelocity) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let P (a : WaveVector → ComplexVelocity) := ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
      periodicModeSynthesis O (fun k => a k i)⟫_ℂ
    let L (t : ℝ) := P (fun k => (viscousRate ν k : ℂ) • c t k)
    let W (t : ℝ) := P (fun k => fullProjectedConvection (c t) (c t) k)
    b ≤ (P (c r)).re → (∀ t ∈ Icc r s, |(∫ q in r..t, L q).re| ≤ b / 8) →
    (∀ t ∈ Icc r s, b / 2 ≤ (P (c t)).re) ∨
      ∃ t ∈ Ioc r s, (P (c t)).re = b / 2 ∧ (∀ q ∈ Ico r t, b / 2 < (P (c q)).re) ∧
        3 * b / 8 ≤ (∫ q in r..t, W q).re := by
  intro c P L W hstart hlinear
  let I := Icc r s
  have hsub : I ⊆ Icc 0 s := Icc_subset_Icc_left hr
  have hc (k : WaveVector) : ContinuousOn (c · k) (Icc 0 s) := hu.continuousOn_velocityFourierCoeff hs k
  have htest (a : ℝ → WaveVector → ComplexVelocity) (ha : ∀ k, ContinuousOn (a · k) I) :
      ContinuousOn (fun t => P (a t)) I := by
    simp only [P, inner_periodicModeSynthesis_eq_modePairing]
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_finset_sum
    intro k _
    exact continuousOn_const.mul ((continuous_apply i).comp_continuousOn (ha k))
  have hP := htest c (fun k => (hc k).mono hsub)
  have hL : ContinuousOn L I := htest _ (fun k => continuousOn_const.smul ((hc k).mono hsub))
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hW : ContinuousOn W I := htest _ (fun k => by
    simp only [fullProjectedConvection_eq_leray]
    exact (smooth_lerayMode k).continuous.comp_continuousOn ((continuousOn_fullConvection hdec hdec hc hc k).mono hsub))
  by_cases hres : ∀ t ∈ I, b / 2 ≤ (P (c t)).re
  · exact Or.inl hres
  push Not at hres
  obtain ⟨q, hq, hdrop⟩ := hres
  have hφ : ContinuousOn (fun t => -(P (c t)).re) (Icc r q) :=
    (Complex.continuous_re.comp_continuousOn hP).neg.mono (Icc_subset_Icc_right hq.2)
  obtain ⟨t, ht, heq, hearly⟩ := exists_first_crossing hq.1 hφ
    (show -(P (c r)).re < -(b / 2) by linarith) (show -(b / 2) ≤ -(P (c q)).re by linarith)
  have htI : t ∈ I := ⟨ht.1.le, ht.2.trans hq.2⟩
  have hI : uIcc r t ⊆ I := by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right htI.2
  have hWi := (hW.mono hI).intervalIntegrable (μ := volume)
  have hLi := (hL.mono hI).intervalIntegrable (μ := volume)
  have hder (z : ℝ) (hz : z ∈ Ioo (min r t) (max r t)) :
      HasDerivWithinAt (fun x => P (c x)) (-W z - L z) (Ioi z) z := by
    rw [min_eq_left ht.1.le, max_eq_right ht.1.le] at hz
    exact (hu.hasDerivWithinAt_fixedBand_pairing hν ⟨hr.trans hz.1.le, (hz.2.trans_le htI.2).trans hs⟩ O v).mono
      Ioi_subset_Ici_self
  have hbalance := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hP.mono hI) hder (hWi.neg.sub hLi)
  change (∫ y in r..t, (-W) y - L y) = _ at hbalance
  rw [intervalIntegral.integral_sub hWi.neg hLi] at hbalance
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hbalance
  have hreal := congrArg Complex.re hbalance
  simp only [Complex.sub_re, Complex.neg_re] at hreal
  refine Or.inr ⟨t, ⟨ht.1, htI.2⟩, neg_injective heq, fun z hz => ?_, ?_⟩
  · exact neg_lt_neg_iff.mp (hearly z hz)
  · linarith [hreal, (abs_le.mp (hlinear t htI)).2]

/-- A charge from testing the full quadratic term against a uniformly
    bounded normalized band profile pays dissipation at the root wavelength. -/
theorem SolvesOn.root_payment_of_projectedConvection_band_charge
    {T ν scale origin r s R B d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) (hR : 0 < R) (hB : 0 < B)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (v : ℝ → WaveVector → ComplexVelocity) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let W (τ : ℝ) := ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v τ k i),
      periodicModeSynthesis O (fun k => fullProjectedConvection (c τ) (c τ) k i)⟫_ℂ
    IntegrableOn W I →
    (∀ᵐ τ ∂volume.restrict I, (∀ k ∈ O, waveDot k (v τ k) = 0) ∧ scale ^ 3 * (∑ k ∈ O, ‖v τ k‖ ^ 2) ≤ B ^ 2) →
    d ≤ ‖∫ τ in I, W τ‖ →
    (ν * d / Real.sqrt (360 * R * B ^ 2)) * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro I c W hW hv hcharge
  let center : ℝ → Space := fun _ => 0
  let D := normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  let K := Real.sqrt (360 * R * B ^ 2)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hD : IntegrableOn D I := normalizedGradientIntegral_integrableOn_refl hu.velocitySmooth hscale hr hrs hs a center
  have hbound : ∀ᵐ τ ∂volume.restrict I, ‖W τ‖ ≤ K * D τ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc), hv] with τ hτ hV
    have ht := physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)
    have hm : c τ 0 = 0 := (hu.velocityFourierCoeff_zero_eq_initial hν ht).trans hmean
    have hwork := norm_projectedConvection_pairing_le_normalizedFourierSource
      (hu.smoothPeriodicSolenoidal_slice ht) hm hscale hR.le O hO (v τ) hV.1 hband hV.2
    have hnorm := norm_normalizedFourierSourceAt hu hscale ht a center
    rw [normalizedFourierSourceAt, dif_pos ht] at hnorm
    exact hwork.trans_eq (congrArg (K * ·) hnorm)
  have hsD : (∫ τ in I, D τ) = scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) :=
    normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hscale hr hrs hs a center
  simpa only [one_mul, K] using root_payment_of_work_charge hν hK zero_lt_one hscale hW hD hbound hcharge
    (by rw [one_mul, hsD])

/-- The same transposition holds at every regular physical slice of the
    normalized time interval. -/
theorem SolvesOn.inner_finitePeriodicSourceTest_normalizedFourierSourceAt
    {T ν scale origin τ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale) (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (J : Finset PeriodicSourceIndex) (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) (H : PeriodicSourceIndex → ℂ) :
    let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    ⟪finitePeriodicSourceTest scale J H, normalizedFourierSourceAt hu hscale origin τ⟫_ℂ =
      ∑ z ∈ J, c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z := by
  intro c
  simp only [normalizedFourierSourceAt, dif_pos ht]
  exact inner_finitePeriodicSourceTest_normalizedFourierSource _ _ hscale J hJ H

/-- A finite bilinear test with a bound on the normalized detector norm
    charges the physical dissipation on its ownership interval. -/
theorem SolvesOn.root_payment_of_finitePeriodicSourceTest_charge
    {T ν scale origin r s K d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) (hK : 0 < K)
    (J : Finset PeriodicSourceIndex) (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) (H : ℝ → PeriodicSourceIndex → ℂ) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let form (τ : ℝ) := ∑ z ∈ J, c τ z.1.1 z.1.2 * c τ z.2.1 z.2.2 * H τ z
    IntegrableOn form I →
      (∀ᵐ τ ∂volume.restrict I, ‖finitePeriodicSourceTest scale J (H τ)‖ ≤ K) →
      d ≤ ‖∫ τ in I, form τ‖ →
      (ν * d / K) * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro I c form hform hG hcharge
  let F := normalizedFourierSourceAt hu hscale origin
  let G (τ : ℝ) := finitePeriodicSourceTest scale J (H τ)
  have heq : (fun τ => (starRingEnd ℂ) (form τ)) =ᶠ[ae (volume.restrict I)] fun τ => ⟪F τ, G τ⟫_ℂ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    have ht := physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)
    have hh : ⟪G τ, F τ⟫_ℂ = form τ := hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt hscale ht J hJ (H τ)
    rw [← hh, inner_conj_symm]
  have hpair : IntegrableOn (fun τ => ⟪F τ, G τ⟫_ℂ) I :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hform).congr heq
  refine root_payment_of_periodic_source_charge hu hν hscale hr hrs hs a hK G hpair hG ?_
  change d ≤ ‖∫ τ in I, ⟪F τ, G τ⟫_ℂ‖
  calc
    d ≤ ‖∫ τ in I, form τ‖ := hcharge
    _ = ‖(starRingEnd ℂ) (∫ τ in I, form τ)‖ := (Complex.norm_conj _).symm
    _ = _ := congrArg norm ((integral_conj (μ := volume.restrict I) (f := form)).symm.trans (integral_congr_ae heq))

end NavierStokes
