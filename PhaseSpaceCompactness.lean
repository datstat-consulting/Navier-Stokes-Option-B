import LacunaryCompactness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Compactness from spatial and Fourier tails

Cut the spectrum to a compact set and restrict the resulting Fourier
integral to a compact spatial set. The doubly localized snapshots admit
uniform finite approximations in `L²`.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

section L2Cutoff

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]

noncomputable def cutoffL2 {s : Set X} (hs : MeasurableSet s) (f : Lp F 2 μ) : Lp F 2 μ :=
  ((Lp.memLp f).indicator hs).toLp (s.indicator f)

theorem ae_cutoffL2_eq {s : Set X} (hs : MeasurableSet s) (f : Lp F 2 μ) :
    (fun x => cutoffL2 hs f x) =ᵐ[μ] s.indicator f :=
  ((Lp.memLp f).indicator hs).coeFn_toLp

private theorem cutoffL2_sub {s : Set X} (hs : MeasurableSet s) (f g : Lp F 2 μ) :
    cutoffL2 hs (f - g) = cutoffL2 hs f - cutoffL2 hs g := by
  apply Lp.ext
  filter_upwards [ae_cutoffL2_eq hs (f - g), ae_cutoffL2_eq hs f, ae_cutoffL2_eq hs g,
    Lp.coeFn_sub f g, Lp.coeFn_sub (cutoffL2 hs f) (cutoffL2 hs g)] with x hfg hf hg hsub hcut
  by_cases hx : x ∈ s
  · have hh : (f - g) x = f x - g x := hsub
    rw [hfg, hcut, Pi.sub_apply, hf, hg, indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, hh]
  · rw [hfg, hcut, Pi.sub_apply, hf, hg, indicator_of_notMem hx, indicator_of_notMem hx,
      indicator_of_notMem hx, sub_zero]

private theorem norm_cutoffL2_sq {s : Set X} (hs : MeasurableSet s) (f : Lp F 2 μ) :
    ‖cutoffL2 hs f‖ ^ 2 = ∫ x in s, ‖f x‖ ^ 2 ∂μ := by
  rw [← integral_sq_norm_lp_eq, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [ae_cutoffL2_eq hs f] with x hx
  rw [hx]
  by_cases hmem : x ∈ s <;> simp [hmem]

private theorem norm_sub_cutoffL2_sq {s : Set X} (hs : MeasurableSet s) (f : Lp F 2 μ) :
    ‖f - cutoffL2 hs f‖ ^ 2 = ∫ x in sᶜ, ‖f x‖ ^ 2 ∂μ := by
  rw [← integral_sq_norm_lp_eq, ← integral_indicator hs.compl]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (cutoffL2 hs f), ae_cutoffL2_eq hs f] with x hx hy
  change (f - cutoffL2 hs f) x = f x - cutoffL2 hs f x at hx
  rw [hx, hy]
  by_cases hmem : x ∈ s <;> simp [hmem]

theorem norm_cutoffL2_le {s : Set X} (hs : MeasurableSet s) (f : Lp F 2 μ) :
    ‖cutoffL2 hs f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_cutoffL2_sq, ← integral_sq_norm_lp_eq]
  exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (Eventually.of_forall fun _ => sq_nonneg _)

theorem continuous_cutoffL2 {s : Set X} (hs : MeasurableSet s) :
    Continuous (cutoffL2 (F := F) (μ := μ) hs) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← cutoffL2_sub hs]
  exact norm_cutoffL2_le hs (f - g)

theorem cutoffL2_eq_self_of_support {s : Set X} (hs : MeasurableSet s) (f : Lp F 2 μ)
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) : cutoffL2 hs f = f := by
  apply Lp.ext
  filter_upwards [ae_cutoffL2_eq hs f, hf] with x hx hzero
  by_cases h : x ∈ s
  · rw [hx, indicator_of_mem h]
  · rw [hx, indicator_of_notMem h, hzero h]

private theorem norm_cutoffL2_le_of_ae_bound {s : Set X} (hs : MeasurableSet s) (hfinite : μ s ≠ ∞)
    (f : Lp F 2 μ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ C) :
    ‖cutoffL2 hs f‖ ≤ Real.sqrt (μ s).toReal * C := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).1
  rw [norm_cutoffL2_sq, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  calc
    _ ≤ ∫ x in s, C ^ 2 ∂μ := integral_mono_ae
      (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).integrableOn)
      (integrableOn_const hfinite) (h.mono fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)
    _ = _ := by simp [smul_eq_mul, Measure.real]

private theorem integrable_cutoffL2_of_lt_top {s : Set X} (hs : MeasurableSet s)
    (hfinite : μ s ≠ ∞) (f : Lp F 2 μ) : Integrable (cutoffL2 hs f : X → F) μ := by
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hfinite.lt_top⟩
  have hi := ((Lp.memLp f).mono_measure (ν := μ.restrict s) Measure.restrict_le_self).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact ((integrable_indicator_iff hs).2 hi).congr (ae_cutoffL2_eq hs f).symm

private theorem integral_norm_cutoffL2_le {s : Set X} (hs : MeasurableSet s)
    (hfinite : μ s ≠ ∞) (f : Lp F 2 μ) :
    (∫ x, ‖cutoffL2 hs f x‖ ∂μ) ≤ ‖f‖ * Real.sqrt (μ s).toReal := by
  let m := μ.restrict s
  have hm : m univ = μ s := Measure.restrict_apply_univ _
  have hmem := (Lp.memLp f).mono_measure (ν := m) Measure.restrict_le_self
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hmem.aestronglyMeasurable
  have hp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hp, hm] at h
  have he := (eLpNorm_mono_measure (f := f) (p := (2 : ℝ≥0∞)) (ν := m) (μ := μ)
    Measure.restrict_le_self)
  have hle := h.trans (mul_le_mul_of_nonneg_right he (zero_le _))
  have htop : (μ s) ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfinite
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_lt_top.ne htop) hle
  rw [ENNReal.toReal_mul, ← Lp.norm_def f, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hr
  calc
    _ = ∫ x in s, ‖f x‖ ∂μ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [ae_cutoffL2_eq hs f] with x hx
      rw [hx]
      by_cases hmem : x ∈ s <;> simp [hmem]
    _ = (eLpNorm f 1 m).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hmem.aestronglyMeasurable]
    _ ≤ _ := hr

end L2Cutoff

local notation "V" => EuclideanSpace ℝ (Fin 3)

section FourierIntegral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem continuous_inverseFourier_of_integrable {f : V → F} (hf : Integrable f) :
    Continuous (𝓕⁻ f) := by
  have hB : Continuous (fun z : V × V => ((-innerₗ V) z.1) z.2) := by
    simpa only [LinearMap.neg_apply, innerₗ_apply_apply] using
      (continuous_inner.neg : Continuous (fun z : V × V => -⟪z.1, z.2⟫_ℝ))
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hB hf

theorem integral_inverseFourier_smul_swap {f : V → F} {p : V → ℂ}
    (hf : Integrable f) (hp : Integrable p) :
    (∫ x, p x • (𝓕⁻ f) x) = ∫ x, (𝓕⁻ p) x • f x := by
  have hB : Continuous (fun z : V × V => ((-innerₗ V) z.1) z.2) := by
    simpa only [LinearMap.neg_apply, innerₗ_apply_apply] using
      (continuous_inner.neg : Continuous (fun z : V × V => -⟪z.1, z.2⟫_ℝ))
  have hflip : (-innerₗ V).flip = -innerₗ V := by
    ext x y
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply, real_inner_comm]
  let M : F →L[ℂ] ℂ →L[ℂ] F := (ContinuousLinearMap.lsmul ℂ ℂ).flip
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip M Real.continuous_fourierChar hB hf hp
  rw [hflip] at h
  exact h

/-- On integrable `L²` input the inverse Fourier transform in `L²` is
    represented by its pointwise inverse Fourier integral. -/
theorem ae_inverseFourierLp_eq_integral_of_integrable (f : Lp F 2 (volume : Measure V))
    (hf : Integrable (f : V → F)) :
    (fun x => (𝓕⁻ f) x) =ᵐ[volume] 𝓕⁻ (f : V → F) := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕⁻ f)).locallyIntegrable (by norm_num))
    (continuous_inverseFourier_of_integrable hf).locallyIntegrable
  intro p hp hpc
  let φ := (hpc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hp)
  change (∫ x, φ x • (𝓕⁻ f) x) = ∫ x, φ x • (𝓕⁻ (f : V → F)) x
  calc
    _ = Lp.toTemperedDistribution (𝓕⁻ f) φ := (Lp.toTemperedDistribution_apply (𝓕⁻ f) φ).symm
    _ = (𝓕⁻ (Lp.toTemperedDistribution f)) φ := by rw [Lp.fourierInv_toTemperedDistribution_eq]
    _ = ∫ x, (𝓕⁻ φ) x • f x := by rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
    _ = _ := by
      have h := (integral_inverseFourier_smul_swap hf φ.integrable).symm
      simpa only [SchwartzMap.fourierInv_coe] using h

/-- On integrable `L²` input the Fourier transform in `L²` agrees almost
    everywhere with its Fourier integral. -/
theorem ae_fourierLp_eq_integral_of_integrable (f : Lp F 2 (volume : Measure V))
    (hf : Integrable (f : V → F)) :
    (fun x => (𝓕 f) x) =ᵐ[volume] 𝓕 (f : V → F) := by
  have hB : Continuous (fun z : V × V => innerₗ V z.1 z.2) := by
    simpa only [innerₗ_apply_apply] using
      (continuous_inner : Continuous (fun z : V × V => ⟪z.1, z.2⟫_ℝ))
  have hflip : (innerₗ V).flip = innerₗ V := by
    ext x y
    simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm]
  have hcont : Continuous (𝓕 (f : V → F)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hB hf
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num))
    hcont.locallyIntegrable
  intro p hp hpc
  let φ := (hpc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hp)
  change (∫ x, φ x • (𝓕 f) x) = ∫ x, φ x • (𝓕 (f : V → F)) x
  calc
    _ = Lp.toTemperedDistribution (𝓕 f) φ := (Lp.toTemperedDistribution_apply (𝓕 f) φ).symm
    _ = (𝓕 (Lp.toTemperedDistribution f)) φ := by rw [Lp.fourier_toTemperedDistribution_eq]
    _ = ∫ x, (𝓕 φ) x • f x := by rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    _ = _ := by
      let M : F →L[ℂ] ℂ →L[ℂ] F := (ContinuousLinearMap.lsmul ℂ ℂ).flip
      have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip M Real.continuous_fourierChar hB hf
        (φ.integrable (μ := (volume : Measure V)))
      rw [hflip] at h
      simpa only [SchwartzMap.fourier_coe] using h.symm

end FourierIntegral

section CompactSnapshots

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "L²" => Lp F 2 (volume : Measure V)

private noncomputable def inverseFourierKernel (x ξ : V) : ℂ :=
  (𝐞 ⟪ξ, x⟫_ℝ : Circle)

private theorem continuous_inverseFourierKernel :
    Continuous (fun z : V × V => inverseFourierKernel z.1 z.2) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))

private theorem norm_inverseFourierKernel (x ξ : V) : ‖inverseFourierKernel x ξ‖ = 1 :=
  Circle.norm_coe _

private noncomputable def bandIntegral (K : Set V) (f : L²) (x : V) : F :=
  ∫ ξ in K, inverseFourierKernel x ξ • f ξ

omit [CompleteSpace F] in
private theorem inverseFourier_cutoffL2_eq_bandIntegral {K : Set V} (hKm : MeasurableSet K)
    (f : L²) (x : V) : (𝓕⁻ (cutoffL2 hKm f : V → F)) x = bandIntegral K f x := by
  rw [Real.fourierInv_eq]
  dsimp only [bandIntegral]
  rw [← integral_indicator hKm]
  apply integral_congr_ae
  filter_upwards [ae_cutoffL2_eq hKm f] with ξ hξ
  rw [hξ, Circle.smul_def]
  by_cases h : ξ ∈ K <;> simp [h, inverseFourierKernel]

private theorem ae_inverseFourier_cutoffL2_eq_bandIntegral {K : Set V} (hK : IsCompact K) (f : L²) :
    (fun x => (𝓕⁻ (cutoffL2 hK.isClosed.measurableSet f)) x) =ᵐ[volume] bandIntegral K f :=
  (ae_inverseFourierLp_eq_integral_of_integrable (cutoffL2 hK.isClosed.measurableSet f)
    (integrable_cutoffL2_of_lt_top hK.isClosed.measurableSet hK.measure_lt_top.ne f)).mono
    fun x hx => hx.trans (inverseFourier_cutoffL2_eq_bandIntegral hK.isClosed.measurableSet f x)

omit [CompleteSpace F] in
private theorem continuous_bandIntegral {K : Set V} (hK : IsCompact K) (f : L²) :
    Continuous (bandIntegral K f) := by
  have h := continuous_inverseFourier_of_integrable
    (integrable_cutoffL2_of_lt_top hK.isClosed.measurableSet hK.measure_lt_top.ne f)
  exact h.congr (inverseFourier_cutoffL2_eq_bandIntegral hK.isClosed.measurableSet f)

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem integrableOn_spectrum {K : Set V} (hK : IsCompact K) (f : L²) : IntegrableOn f K :=
  (integrable_indicator_iff hK.isClosed.measurableSet).1
    ((integrable_cutoffL2_of_lt_top hK.isClosed.measurableSet hK.measure_lt_top.ne f).congr
      (ae_cutoffL2_eq hK.isClosed.measurableSet f))

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem integral_norm_spectrum_le {K : Set V} (hK : IsCompact K) (f : L²) :
    (∫ ξ in K, ‖f ξ‖) ≤ ‖f‖ * Real.sqrt ((volume : Measure V) K).toReal := by
  have he : (∫ ξ, ‖cutoffL2 hK.isClosed.measurableSet f ξ‖) = ∫ ξ in K, ‖f ξ‖ := by
    rw [← integral_indicator hK.isClosed.measurableSet]
    apply integral_congr_ae
    filter_upwards [ae_cutoffL2_eq hK.isClosed.measurableSet f] with ξ hξ
    rw [hξ]
    by_cases h : ξ ∈ K <;> simp [h]
  exact he ▸ integral_norm_cutoffL2_le hK.isClosed.measurableSet hK.measure_lt_top.ne f

omit [CompleteSpace F] in
private theorem norm_bandIntegral_le (K : Set V) (f : L²) (x : V) :
    ‖bandIntegral K f x‖ ≤ ∫ ξ in K, ‖f ξ‖ := by
  unfold bandIntegral
  simpa only [norm_smul, norm_inverseFourierKernel, one_mul] using
    norm_integral_le_integral_norm (μ := volume.restrict K) (fun ξ => inverseFourierKernel x ξ • f ξ)

/-- A compact Fourier band gives the (L^2)-to-(L^infty) Bernstein bound
    with the square root of its volume as constant. -/
theorem ae_norm_le_of_compact_fourier_support {K : Set V} (hK : IsCompact K) (f : L²)
    (hsupp : ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 f) ξ = 0) :
    ∀ᵐ x ∂(volume : Measure V), ‖f x‖ ≤ Real.sqrt ((volume : Measure V) K).toReal * ‖f‖ := by
  have hcut := cutoffL2_eq_self_of_support hK.isClosed.measurableSet (𝓕 f) hsupp
  have hrep := ae_inverseFourier_cutoffL2_eq_bandIntegral hK (𝓕 f)
  have hinverse : 𝓕⁻ (𝓕 f) = f := (Lp.fourierTransformₗᵢ V F).symm_apply_apply f
  rw [hcut, hinverse] at hrep
  filter_upwards [hrep] with x hx
  calc
    _ = ‖bandIntegral K (𝓕 f) x‖ := congrArg norm hx
    _ ≤ ∫ ξ in K, ‖(𝓕 f) ξ‖ := norm_bandIntegral_le _ _ _
    _ ≤ _ := by
      simpa only [Lp.norm_fourier_eq, mul_comm] using integral_norm_spectrum_le hK (𝓕 f)

/-- A strong limit of packets in the same measurable Fourier band remains
    in that band. -/
theorem ae_fourier_support_of_tendsto {K : Set V} (hK : MeasurableSet K) {u : ℕ → L²} {w : L²}
    (hlim : Tendsto u atTop (𝓝 w))
    (hband : ∀ n, ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 (u n)) ξ = 0) :
    ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 w) ξ = 0 := by
  let Fhat := Lp.fourierTransformₗᵢ V F
  have hFourier : Tendsto (fun n => Fhat (u n)) atTop (𝓝 (Fhat w)) :=
    (Fhat.continuous.tendsto w).comp hlim
  have hcut : Tendsto (fun n => cutoffL2 hK (Fhat (u n))) atTop (𝓝 (cutoffL2 hK (Fhat w))) :=
    ((continuous_cutoffL2 hK).tendsto _).comp hFourier
  have hfixed : cutoffL2 hK (Fhat w) = Fhat w :=
    tendsto_nhds_unique_of_eventuallyEq hcut hFourier
      (Eventually.of_forall fun n => cutoffL2_eq_self_of_support hK (Fhat (u n)) (hband n))
  filter_upwards [ae_cutoffL2_eq hK (Fhat w)] with ξ hξ hout
  rw [hfixed, indicator_of_notMem hout] at hξ
  exact hξ

omit [CompleteSpace F] in
private theorem bandIntegral_dist_le {K : Set V} (hK : IsCompact K) (f : L²) (x y : V)
    {δ : ℝ} (hδ : ∀ ξ ∈ K, ‖inverseFourierKernel x ξ - inverseFourierKernel y ξ‖ ≤ δ) :
    dist (bandIntegral K f x) (bandIntegral K f y) ≤ δ * (∫ ξ in K, ‖f ξ‖) := by
  have hf := integrableOn_spectrum hK f
  have hi (z : V) : Integrable (fun ξ => inverseFourierKernel z ξ • f ξ) (volume.restrict K) :=
    hf.bdd_smul 1 ((continuous_inverseFourierKernel.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => (norm_inverseFourierKernel z ξ).le)
  rw [dist_eq_norm, bandIntegral, bandIntegral, ← integral_sub (hi x) (hi y)]
  calc
    _ ≤ ∫ ξ in K, ‖inverseFourierKernel x ξ • f ξ - inverseFourierKernel y ξ • f ξ‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in K, δ * ‖f ξ‖ := by
      refine integral_mono_ae ((hi x).sub (hi y)).norm (hf.norm.const_mul δ) ?_
      filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with ξ hξ
      rw [← sub_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right (hδ ξ hξ) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

omit [CompleteSpace F] in
private theorem isCompact_closure_range_bandIntegral [ProperSpace F] {ι : Type*}
    {S K : Set V} (hS : IsCompact S) (hK : IsCompact K) [CompactSpace S]
    (v : ι → L²) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i, ‖v i‖ ≤ M) :
    IsCompact (closure (range fun i =>
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x : S => bandIntegral K (v i) x, (continuous_bandIntegral hK _).comp continuous_subtype_val⟩)) := by
  let U (i : ι) : BoundedContinuousFunction S F := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => bandIntegral K (v i) x, (continuous_bandIntegral hK _).comp continuous_subtype_val⟩
  let C := M * Real.sqrt ((volume : Measure V) K).toReal
  have hC : 0 ≤ C := mul_nonneg hM (Real.sqrt_nonneg _)
  have hInt (i : ι) : (∫ ξ in K, ‖v i ξ‖) ≤ C :=
    (integral_norm_spectrum_le hK (v i)).trans (mul_le_mul_of_nonneg_right (hbound i) (Real.sqrt_nonneg _))
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 C) (isCompact_closedBall _ _)
  · rintro _ x ⟨i, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_bandIntegral_le K (v i) x).trans (hInt i)
  · apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro η hη
    let r := η / (C + 1)
    have hden : 0 < C + 1 := by positivity
    have hr : 0 < r := div_pos hη hden
    have huc := (hS.prod hK).uniformContinuousOn_of_continuous continuous_inverseFourierKernel.continuousOn
    obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc r hr
    refine ⟨d, hd, fun x y hxy f => ?_⟩
    obtain ⟨i, hi⟩ := f.property
    change dist ((f : BoundedContinuousFunction S F) x) ((f : BoundedContinuousFunction S F) y) < η
    rw [← hi]
    have hkernel (ξ : V) (hξ : ξ ∈ K) : ‖inverseFourierKernel x ξ - inverseFourierKernel y ξ‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (hmod (x, ξ) ⟨x.property, hξ⟩ (y, ξ) ⟨y.property, hξ⟩ (by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hxy hd)).le
    change dist (bandIntegral K (v i) x) (bandIntegral K (v i) y) < η
    calc
      _ ≤ r * (∫ ξ in K, ‖v i ξ‖) := bandIntegral_dist_le hK _ _ _ hkernel
      _ ≤ r * C := mul_le_mul_of_nonneg_left (hInt i) hr.le
      _ < η := by
        have he : r * (C + 1) = η := div_mul_cancel₀ _ hden.ne'
        linarith

set_option maxHeartbeats 450000 in
/-- A bounded Fourier family restricted to a compact band and then to a
    compact spatial set has compact closure in physical `L²`. -/
theorem isCompact_closure_spatialFourierCutoff [ProperSpace F] {ι : Type*}
    {S K : Set V} (hS : IsCompact S) (hK : IsCompact K)
    (v : ι → L²) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i, ‖v i‖ ≤ M) :
    IsCompact (closure (range fun i => cutoffL2 hS.isClosed.measurableSet
      (𝓕⁻ (cutoffL2 hK.isClosed.measurableSet (v i))))) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let U (i : ι) : BoundedContinuousFunction S F := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => bandIntegral K (v i) x, (continuous_bandIntegral hK _).comp continuous_subtype_val⟩
  have hU : TotallyBounded (range U) :=
    (isCompact_closure_range_bandIntegral hS hK v hM hbound).totallyBounded.subset subset_closure
  let b (i : ι) : L² := 𝓕⁻ (cutoffL2 hK.isClosed.measurableSet (v i))
  let P (i : ι) : L² := cutoffL2 hS.isClosed.measurableSet (b i)
  let D := Real.sqrt ((volume : Measure V) S).toReal
  have hpair (i j : ι) : ‖P i - P j‖ ≤ D * ‖U i - U j‖ := by
    dsimp only [P]
    rw [← cutoffL2_sub]
    refine norm_cutoffL2_le_of_ae_bound hS.isClosed.measurableSet hS.measure_lt_top.ne
      (b i - b j) (norm_nonneg _) ?_
    have he (k : ι) : (fun x => b k x) =ᵐ[volume] bandIntegral K (v k) :=
      ae_inverseFourier_cutoffL2_eq_bandIntegral hK (v k)
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet,
      (he i).filter_mono (ae_mono Measure.restrict_le_self), (he j).filter_mono (ae_mono Measure.restrict_le_self),
      (Lp.coeFn_sub (b i) (b j)).filter_mono (ae_mono Measure.restrict_le_self)] with x hx hi hj hij
    change (b i - b j) x = b i x - b j x at hij
    rw [hij, hi, hj]
    exact BoundedContinuousFunction.norm_coe_le_norm (U i - U j) ⟨x, hx⟩
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  change TotallyBounded (range P)
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let r := ε / (D + 1)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hden : 0 < D + 1 := by positivity
  have hr : 0 < r := div_pos hε hden
  obtain ⟨centers, hc, hcfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hU r hr
  choose i hi using fun c : centers => hc c.property
  letI : Finite centers := hcfin
  refine ⟨range (fun c : centers => P (i c)), finite_range _, ?_⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, hcm, hdist⟩ := mem_iUnion₂.mp (hcover (mem_range_self j))
  let c' : centers := ⟨c, hcm⟩
  let k := i c'
  have hk : dist (U j) (U k) < r := by rwa [show U k = c from hi c']
  refine mem_iUnion₂.mpr ⟨P k, mem_range_self c', Metric.mem_ball.mpr ?_⟩
  rw [dist_eq_norm] at hk ⊢
  calc
    _ ≤ D * ‖U j - U k‖ := hpair _ _
    _ ≤ D * r := mul_le_mul_of_nonneg_left hk.le hD
    _ < ε := by
      have he : r * (D + 1) = ε := div_mul_cancel₀ _ hden.ne'
      linarith

/-- Uniform small spatial and frequency `L²` tails make a bounded family
    of snapshots relatively compact. -/
theorem isCompact_closure_of_phaseSpace_tight [ProperSpace F]
    {A : Set L²} {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ f ∈ A, ‖f‖ ≤ M)
    (hspace : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ f ∈ A, (∫ x in Kᶜ, ‖f x‖ ^ 2) ≤ ε ^ 2)
    (hfreq : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ f ∈ A, (∫ x in Kᶜ, ‖(𝓕 f) x‖ ^ 2) ≤ ε ^ 2) :
    IsCompact (closure A) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨S, hS, htailS⟩ := hspace δ hδ
  obtain ⟨K, hK, htailK⟩ := hfreq δ hδ
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let U (f : A) : BoundedContinuousFunction S F :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => bandIntegral K (𝓕 (f : L²)) x, (continuous_bandIntegral hK _).comp continuous_subtype_val⟩
  have hUK : IsCompact (closure (range U)) :=
    isCompact_closure_range_bandIntegral hS hK (fun f : A => 𝓕 (f : L²)) hM
      (fun f => (Lp.norm_fourier_eq (f : L²)).trans_le (hbound _ f.property))
  let b (f : A) : L² := 𝓕⁻ (cutoffL2 hK.isClosed.measurableSet (𝓕 (f : L²)))
  let P (f : A) : L² := cutoffL2 hS.isClosed.measurableSet (b f)
  have hrow (f : A) : ‖(f : L²) - P f‖ ≤ 2 * δ := by
    have hsp : ‖(f : L²) - cutoffL2 hS.isClosed.measurableSet (f : L²)‖ ≤ δ := by
      apply (sq_le_sq₀ (norm_nonneg _) hδ.le).1
      rw [norm_sub_cutoffL2_sq]
      exact htailS _ f.property
    have hfr : ‖(f : L²) - b f‖ ≤ δ := by
      apply (sq_le_sq₀ (norm_nonneg _) hδ.le).1
      rw [← Lp.norm_fourier_eq ((f : L²) - b f)]
      have he : 𝓕 ((f : L²) - b f) = 𝓕 (f : L²) - cutoffL2 hK.isClosed.measurableSet (𝓕 (f : L²)) := by
        change (FourierTransform.fourierₗ ℂ L²) ((f : L²) - b f) = _
        rw [map_sub]
        change 𝓕 (f : L²) - 𝓕 (b f) = _
        dsimp only [b]
        simp
      rw [he, norm_sub_cutoffL2_sq]
      exact htailK _ f.property
    have hadd : (f : L²) - P f = ((f : L²) - cutoffL2 hS.isClosed.measurableSet (f : L²)) +
        cutoffL2 hS.isClosed.measurableSet ((f : L²) - b f) := by
      rw [cutoffL2_sub]
      dsimp only [P]
      abel
    rw [hadd]
    exact (norm_add_le _ _).trans ((add_le_add hsp ((norm_cutoffL2_le _ _).trans hfr)).trans_eq (two_mul δ).symm)
  let D := Real.sqrt ((volume : Measure V) S).toReal
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hpair (f g : A) : ‖P f - P g‖ ≤ D * ‖U f - U g‖ := by
    dsimp only [P]
    rw [← cutoffL2_sub]
    refine norm_cutoffL2_le_of_ae_bound hS.isClosed.measurableSet hS.measure_lt_top.ne
      (b f - b g) (norm_nonneg _) ?_
    have he (u : A) : (fun x => b u x) =ᵐ[volume] bandIntegral K (𝓕 (u : L²)) :=
      ae_inverseFourier_cutoffL2_eq_bandIntegral hK (𝓕 (u : L²))
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet,
      (he f).filter_mono (ae_mono Measure.restrict_le_self), (he g).filter_mono (ae_mono Measure.restrict_le_self),
      (Lp.coeFn_sub (b f) (b g)).filter_mono (ae_mono Measure.restrict_le_self)] with x hx hf hg hfg
    change (b f - b g) x = b f x - b g x at hfg
    rw [hfg, hf, hg]
    exact BoundedContinuousFunction.norm_coe_le_norm (U f - U g) ⟨x, hx⟩
  let r := (ε / 4) / (D + 1)
  have hden : 0 < D + 1 := by positivity
  have hr : 0 < r := div_pos (by positivity) hden
  obtain ⟨centers, hc, hcfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (hUK.totallyBounded.subset subset_closure) r hr
  choose u hu using fun c : centers => hc c.property
  letI : Finite centers := hcfin
  refine ⟨range (fun c : centers => (u c : L²)), finite_range _, ?_⟩
  intro f hf
  let f' : A := ⟨f, hf⟩
  obtain ⟨c, hcm, hdist⟩ := mem_iUnion₂.mp (hcover (mem_range_self f'))
  let c' : centers := ⟨c, hcm⟩
  let g := u c'
  have hg : dist (U f') (U g) < r := by
    rw [show U g = c from hu c']
    exact hdist
  refine mem_iUnion₂.mpr ⟨g, mem_range_self c', Metric.mem_ball.mpr ?_⟩
  have hp : dist (P f') (P g) ≤ D * r := by
    rw [dist_eq_norm] at hg ⊢
    exact (hpair f' g).trans (mul_le_mul_of_nonneg_left hg.le hD)
  have hrt : D * r ≤ ε / 4 := by
    have ht : r * (D + 1) = ε / 4 := div_mul_cancel₀ _ hden.ne'
    linarith [ht, hr]
  have hf' : dist f (P f') ≤ 2 * δ := by simpa only [dist_eq_norm] using hrow f'
  have hg' : dist (P g) (g : L²) ≤ 2 * δ := by
    rw [dist_comm]
    simpa only [dist_eq_norm] using hrow g
  calc
    dist f (g : L²) ≤ dist f (P f') + dist (P f') (g : L²) := dist_triangle _ _ _
    _ ≤ dist f (P f') + (dist (P f') (P g) + dist (P g) (g : L²)) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε := by linarith [hf', hg', hp.trans hrt, hε, show δ = ε / 8 from rfl]

/-- Phase-space tightness and the weak time derivative estimate give strong
    time traces through both endpoints of a backward window. -/
theorem exists_uniform_snapshot_limit_of_phaseSpace_tight [ProperSpace F]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b M D : ℝ} {A : Set L²} (hM : 0 ≤ M) (hD : 0 ≤ D) (hbound : ∀ f ∈ A, ‖f‖ ≤ M)
    (hspace : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ f ∈ A, (∫ x in Kᶜ, ‖f x‖ ^ 2) ≤ ε ^ 2)
    (hfreq : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ f ∈ A, (∫ x in Kᶜ, ‖(𝓕 f) x‖ ^ 2) ≤ ε ^ 2)
    {j : L² → H} (hj : Continuous j) (hinj : Function.Injective j)
    (u : ℕ → ℝ → L²) (hu : ∀ n t, t ∈ Icc a b → u n t ∈ A)
    (g : ℕ → ℝ → H) (hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc a b)))
    (hg : ∀ n, eLpNorm (g n) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal D)
    (hincrement : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      j (u n t) - j (u n s) = ∫ r in s..t, g n r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : C(Icc a b, L²),
      TendstoUniformly (fun n (t : Icc a b) => u (φ n) t) w atTop ∧ ∀ t, w t ∈ closure A :=
  compact_snapshots_uniform_subsequence_of_L43_derivative hD
    (isCompact_closure_of_phaseSpace_tight hM hbound hspace hfreq) hj hinj u
    (fun n t ht => subset_closure (hu n t ht)) g hgm hg hincrement

end CompactSnapshots

end NavierStokes
