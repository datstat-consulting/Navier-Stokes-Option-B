import PhaseSpaceCompactness
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# The low Fourier Hessian

In the affine coordinates the inverse Fourier integral of a compactly
supported frequency field is smooth. One power of the spectral radius
times the first Fourier moment controls its spatial Hessian.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)

section Projection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Fourier spectrum restricted to the low ball in the affine chart. -/
noncomputable def affineLowSpectrum (r : ℝ) (u : Lp F 2 vol) : Lp F 2 vol :=
  cutoffL2 (measurableSet_closedBall (x := (0 : V)) (ε := r)) (𝓕 u)

theorem continuous_affineLowSpectrum (r : ℝ) : Continuous (affineLowSpectrum (F := F) r) :=
  (continuous_cutoffL2 measurableSet_closedBall).comp (Lp.fourierTransformₗᵢ V F).continuous

theorem norm_affineLowSpectrum_le (r : ℝ) (u : Lp F 2 vol) :
    ‖affineLowSpectrum r u‖ ≤ ‖u‖ :=
  (norm_cutoffL2_le measurableSet_closedBall (𝓕 u)).trans_eq (Lp.norm_fourier_eq u)

theorem ae_affineLowSpectrum_eq_zero (r : ℝ) (u : Lp F 2 vol) :
    ∀ᵐ ξ ∂vol, r < ‖ξ‖ → affineLowSpectrum r u ξ = 0 := by
  filter_upwards [ae_cutoffL2_eq (s := Metric.closedBall (0 : V) r) measurableSet_closedBall (𝓕 u)] with ξ hξ h
  have hout : ξ ∉ Metric.closedBall (0 : V) r := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
  exact hξ.trans (indicator_of_notMem hout _)

end Projection

/-- The first Fourier moment on a ball controls the Hessian of the
    reconstructed low velocity with a factor of the spectral radius. -/
theorem smooth_and_norm_fderiv_fderiv_inverseFourier_le_of_spectral_ball
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : V → F} (hf : Integrable f vol) {r : ℝ}
    (hsupp : ∀ᵐ ξ ∂vol, r < ‖ξ‖ → f ξ = 0) :
    ContDiff ℝ ∞ (𝓕⁻ f) ∧
      ∀ x : V, ‖fderiv ℝ (fderiv ℝ (𝓕⁻ f)) x‖ ≤
        (2 * Real.pi) ^ 2 * r * ∫ ξ, ‖ξ‖ * ‖f ξ‖ := by
  let g (ξ : V) := f (-ξ)
  have hn := (volume : Measure V).measurePreserving_neg
  have hg : Integrable g vol := hn.integrable_comp_of_integrable hf
  have hgSupp : ∀ᵐ ξ ∂vol, r < ‖ξ‖ → g ξ = 0 := by
    filter_upwards [hn.quasiMeasurePreserving.ae hsupp] with ξ hξ
    simpa only [g, norm_neg] using hξ
  have hMoment (n : ℕ) : Integrable (fun ξ => ‖ξ‖ ^ n * ‖g ξ‖) vol := by
    refine (hg.norm.const_mul (r ^ n)).mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul hg.aestronglyMeasurable.norm) ?_
    filter_upwards [hgSupp] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    by_cases h : ‖ξ‖ ≤ r
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h n) (norm_nonneg _)
    · rw [hξ (lt_of_not_ge h), norm_zero, mul_zero, mul_zero]
  have hOne : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) vol := by
    simpa only [pow_one] using hMoment 1
  rw [Real.fourierInv_eq_fourier_comp_neg]
  change ContDiff ℝ ∞ (𝓕 g) ∧ _
  refine ⟨Real.contDiff_fourier (N := ⊤) (fun n _ => hMoment n), ?_⟩
  intro x
  let k (ξ : V) := VectorFourier.fourierPowSMulRight (innerSL ℝ) g ξ 2
  have hderiv : iteratedFDeriv ℝ 2 (𝓕 g) = 𝓕 k :=
    Real.iteratedFDeriv_fourier (N := 2) (fun n _ => hMoment n) hg.aestronglyMeasurable (by norm_num)
  have hk : Integrable k vol :=
    VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hMoment 2) hg.aestronglyMeasurable
  have hinner : ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro ξ
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => norm_inner_le_norm ξ v)
  have hbase : 2 * Real.pi * ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖ ≤ 2 * Real.pi :=
    mul_le_of_le_one_right (by positivity) hinner
  have hnorm (ξ : V) : ‖k ξ‖ ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖g ξ‖ := by
    refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) g ξ 2).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase 2) (sq_nonneg _))
      (norm_nonneg _)
  have hle : ∀ᵐ ξ ∂vol, ‖k ξ‖ ≤ ((2 * Real.pi) ^ 2 * r) * (‖ξ‖ * ‖g ξ‖) := by
    filter_upwards [hgSupp] with ξ hξ
    by_cases h : ‖ξ‖ ≤ r
    · calc
        _ ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖g ξ‖ := hnorm ξ
        _ = ((2 * Real.pi) ^ 2 * ‖ξ‖) * (‖ξ‖ * ‖g ξ‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by positivity)
    · exact (hnorm ξ).trans_eq (by rw [hξ (lt_of_not_ge h)]; simp)
  have hIntegral :
      (∫ ξ, ‖ξ‖ * ‖g ξ‖) = ∫ ξ, ‖ξ‖ * ‖f ξ‖ := by
    simpa only [g, norm_neg] using
      (integral_neg_eq_self (μ := vol) (f := fun ξ => ‖ξ‖ * ‖f ξ‖))
  rw [← norm_iteratedFDeriv_one (fderiv ℝ (𝓕 g)), norm_iteratedFDeriv_fderiv, hderiv, Real.fourier_eq]
  calc
    _ ≤ ∫ ξ, ‖k ξ‖ := by
      simpa only [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul] using
        norm_integral_le_integral_norm (fun ξ : V => 𝐞 (-⟪ξ, x⟫_ℝ) • k ξ)
    _ ≤ ∫ ξ, ((2 * Real.pi) ^ 2 * r) * (‖ξ‖ * ‖g ξ‖) :=
      integral_mono_ae hk.norm (hOne.const_mul _) hle
    _ = _ := by rw [integral_const_mul, hIntegral]

/-- The Fourier energy of the low band bounds its Hessian. The square
    root of the band volume is the Cauchy–Schwarz constant. -/
theorem smooth_and_norm_fderiv_fderiv_inverseFourier_le_of_spectral_ball_l2
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : V → F} (hf : MemLp f 2 vol) {r : ℝ} (hr : 0 ≤ r)
    (hsupp : ∀ᵐ ξ ∂vol, r < ‖ξ‖ → f ξ = 0) :
    ContDiff ℝ ∞ (𝓕⁻ f) ∧
      ∀ x : V, ‖fderiv ℝ (fderiv ℝ (𝓕⁻ f)) x‖ ≤
        (2 * Real.pi) ^ 2 * r ^ 2 * Real.sqrt (vol (Metric.closedBall 0 r)).toReal *
          (eLpNorm f 2 vol).toReal := by
  let K := Metric.closedBall (0 : V) r
  let μ := (volume : Measure V).restrict K
  have hKm : MeasurableSet K := measurableSet_closedBall
  have hKf : vol K ≠ ⊤ := (isCompact_closedBall (0 : V) r).measure_lt_top.ne
  have hμ : μ univ = vol K := Measure.restrict_apply_univ _
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact hKf.lt_top⟩
  have hmem : MemLp f 2 μ := hf.mono_measure Measure.restrict_le_self
  have hfi : Integrable f μ := hmem.integrable (by norm_num)
  have hId : K.indicator f =ᵐ[vol] f := by
    filter_upwards [hsupp] with ξ hξ
    by_cases h : ξ ∈ K
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hξ]
      simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using h
  have hF : Integrable f vol := ((integrable_indicator_iff hKm).mpr hfi).congr hId
  have hbound : (∫ ξ, ‖f ξ‖) ≤ Real.sqrt (vol K).toReal * (eLpNorm f 2 vol).toReal := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hmem.aestronglyMeasurable
    have hp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hp, hμ] at h
    have hLp := h.trans (mul_le_mul_left
      (eLpNorm_mono_measure (f := f) (p := (2 : ℝ≥0∞)) (ν := μ) (μ := vol) Measure.restrict_le_self) _)
    have hReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKf)) hLp
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, mul_comm] at hReal
    have hEq : (∫ ξ, ‖f ξ‖) = ∫ ξ in K, ‖f ξ‖ := by
      rw [← integral_indicator hKm]
      refine integral_congr_ae ?_
      filter_upwards [hId] with ξ hξ
      rw [← hξ]
      by_cases h : ξ ∈ K <;> simp [h]
    rwa [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hmem.aestronglyMeasurable, ← hEq] at hReal
  have hMoment : (∫ ξ, ‖ξ‖ * ‖f ξ‖) ≤ r * (∫ ξ, ‖f ξ‖) := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun ξ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hF.norm.const_mul r)
    filter_upwards [hsupp] with ξ hξ
    by_cases h : ‖ξ‖ ≤ r
    · exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    · simp [hξ (lt_of_not_ge h)]
  obtain ⟨hsmooth, hnorm⟩ := smooth_and_norm_fderiv_fderiv_inverseFourier_le_of_spectral_ball hF hsupp
  refine ⟨hsmooth, fun x => (hnorm x).trans ?_⟩
  calc
    _ ≤ (2 * Real.pi) ^ 2 * r * (r * (Real.sqrt (vol K).toReal * (eLpNorm f 2 vol).toReal)) :=
      mul_le_mul_of_nonneg_left (hMoment.trans (mul_le_mul_of_nonneg_left hbound hr))
        (mul_nonneg (sq_nonneg _) hr)
    _ = _ := by dsimp only [K]; ring

/-- The squared spectral radius factors out of a local Hessian bound.
    The time majorant uses the Fourier energy and the unit-band volume,
    so its constant is common to all spectral radii at most one. -/
theorem memLp_and_inverseFourier_hessian_bound_of_low_spectrum
    {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : F →L[ℝ] V) {a : X → Lp F 2 vol} (ha : MemLp a 2 μ)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hsupp : ∀ t, ∀ᵐ ξ ∂vol, r < ‖ξ‖ → a t ξ = 0) :
    let H (t : X) := ((2 * Real.pi) ^ 2 * Real.sqrt (vol (Metric.closedBall 0 1)).toReal * ‖E‖) * ‖a t‖
    MemLp H 2 μ ∧ (∀ t, 0 ≤ H t) ∧
      ∀ t x, ‖fderiv ℝ (fderiv ℝ (fun y => E ((𝓕⁻ (a t : V → F)) y))) x‖ ≤ r ^ 2 * H t := by
  intro H
  have hH : MemLp H 2 μ :=
    ha.norm.const_smul ((2 * Real.pi) ^ 2 * Real.sqrt (vol (Metric.closedBall 0 1)).toReal * ‖E‖)
  refine ⟨hH, fun _ => by dsimp [H]; positivity, ?_⟩
  have hvol : Real.sqrt (vol (Metric.closedBall 0 r)).toReal ≤ Real.sqrt (vol (Metric.closedBall 0 1)).toReal :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono (isCompact_closedBall (0 : V) 1).measure_lt_top.ne
      (measure_mono (Metric.closedBall_subset_closedBall hr₁)))
  intro t x
  let u := 𝓕⁻ (a t : V → F)
  obtain ⟨hu, hessian⟩ :=
    smooth_and_norm_fderiv_fderiv_inverseFourier_le_of_spectral_ball_l2 (Lp.memLp (a t)) hr (hsupp t)
  have hproj : ‖iteratedFDeriv ℝ 2 (E ∘ u) x‖ ≤ ‖E‖ * ‖iteratedFDeriv ℝ 2 u x‖ := by
    rw [E.iteratedFDeriv_comp_left (show ContDiffAt ℝ ∞ u x from hu.contDiffAt)
      (WithTop.coe_le_coe.mpr le_top)]
    exact E.norm_compContinuousMultilinearMap_le _
  change ‖fderiv ℝ (fderiv ℝ (E ∘ u)) x‖ ≤ _
  rw [← norm_iteratedFDeriv_one (fderiv ℝ (E ∘ u)), norm_iteratedFDeriv_fderiv]
  rw [← norm_iteratedFDeriv_fderiv (f := u) (n := 1), norm_iteratedFDeriv_one] at hproj
  have hv := hessian x
  rw [← Lp.norm_def (a t)] at hv
  calc
    _ ≤ ‖E‖ * ((2 * Real.pi) ^ 2 * r ^ 2 * Real.sqrt (vol (Metric.closedBall 0 r)).toReal * ‖a t‖) :=
      hproj.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    _ ≤ ‖E‖ * ((2 * Real.pi) ^ 2 * r ^ 2 * Real.sqrt (vol (Metric.closedBall 0 1)).toReal * ‖a t‖) := by
      gcongr
    _ = _ := by dsimp only [H]; ring

end NavierStokes
