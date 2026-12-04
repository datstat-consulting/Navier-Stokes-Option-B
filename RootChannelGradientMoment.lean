import RootChannelSchwartzSynthesis
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVol := (vol).prod vol

theorem integral_norm_phaseCoefficient_le {K : Set (V × V)} (hK : IsCompact K)
    (g : Lp ℂ 2 phaseVol) : (∫ z in K, ‖g z‖ ∂phaseVol) ≤ ‖g‖ * Real.sqrt (phaseVol K).toReal := by
  let m := phaseVol.restrict K
  have hg := (Lp.memLp g).mono_measure (ν := m) Measure.restrict_le_self
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hg.aestronglyMeasurable
  have hp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hp, show m univ = phaseVol K from Measure.restrict_apply_univ _] at h
  have hm := eLpNorm_mono_measure (f := g) (p := (2 : ℝ≥0∞)) (ν := m) (μ := phaseVol)
    Measure.restrict_le_self
  have hTop : (phaseVol K) ^ (1 / 2 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp g).eLpNorm_lt_top.ne hTop)
    (h.trans (mul_le_mul_of_nonneg_right hm (zero_le _)))
  rw [ENNReal.toReal_mul, ← Lp.norm_def g, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hr
  calc
    _ = (eLpNorm g 1 m).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable]
    _ ≤ _ := hr

/-- A first frequency derivative of the coordinate-weighted spectrum
equals the corresponding first spatial moment of the gradient in norm. -/
noncomputable def rootChannelFrequencyGradientMoment (b a : V) (w : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  LineDeriv.lineDerivOp a (SchwartzMap.smulLeftCLM ℂ (fun ξ : V => ⟪b, ξ⟫_ℝ) (𝓕 w))

/-- Multiplication by a spatial coordinate after a directional derivative. -/
noncomputable def rootChannelSpatialGradientMoment (b a : V) (w : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : V => ⟪a, x⟫_ℝ) (LineDeriv.lineDerivOp b w)

theorem fourier_rootChannelSpatialGradientMoment (b a : V) (w : 𝓢(V, ℂ)) :
    (𝓕 (rootChannelSpatialGradientMoment b a w) : 𝓢(V, ℂ)) = -rootChannelFrequencyGradientMoment b a w := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := by dsimp [c]; simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h := SchwartzMap.lineDerivOp_fourier_eq (LineDeriv.lineDerivOp b w) a
  rw [SchwartzMap.fourier_lineDerivOp_eq, LineDeriv.lineDerivOp_smul] at h
  have hInner (v : V) : (fun x : V => ⟪x, v⟫_ℝ) = fun x => ⟪v, x⟫_ℝ :=
    funext fun x => (real_inner_comm x v).symm
  rw [hInner b, hInner a] at h
  change c • rootChannelFrequencyGradientMoment b a w =
    (𝓕 ((-c) • rootChannelSpatialGradientMoment b a w) : 𝓢(V, ℂ)) at h
  simp only [FourierTransform.fourier_smul] at h
  have he := congrArg (fun f : 𝓢(V, ℂ) => c⁻¹ • f) h
  simp only [neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hc, one_smul] at he
  rw [he, neg_neg]

theorem norm_rootChannelSpatialGradientMoment (b a : V) (w : 𝓢(V, ℂ)) :
    ‖(rootChannelSpatialGradientMoment b a w).toLp 2 vol‖ =
      ‖(rootChannelFrequencyGradientMoment b a w).toLp 2 vol‖ := by
  rw [← Lp.norm_fourier_eq ((rootChannelSpatialGradientMoment b a w).toLp 2 vol),
    SchwartzMap.toLp_fourier_eq, fourier_rootChannelSpatialGradientMoment]
  let P := SchwartzMap.toLpCLM ℂ ℂ 2 vol
  change ‖P (-rootChannelFrequencyGradientMoment b a w)‖ = ‖P (rootChannelFrequencyGradientMoment b a w)‖
  rw [map_neg, norm_neg]

set_option maxHeartbeats 1500000 in
/-- A fixed compact normalized phase box and smooth outer band bound the
first gradient moment uniformly in the signal and the supported phase mask. -/
theorem exists_bound_rootChannelFrequencyGradientMoment
    (p : V → ℝ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (V × V)} (hK : IsCompact K) (b : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : V × V → ℝ) (ha : Measurable a) (hab : ∀ z, |a z| ≤ 1),
      (∀ᵐ z ∂phaseVol, z ∉ K → a z = 0) → ∀ f : Signal,
      ∃ w : 𝓢(V, ℂ), w.toLp 2 vol =
        rootFourierBand p hp.continuous.measurable hb (shortTimeAntiWick ψ hψ a ha hab f) ∧
      ∀ d : V, ‖(rootChannelFrequencyGradientMoment b d w).toLp 2 vol‖ ≤ C * ‖d‖ * ‖f‖ := by
  let S := tsupport p
  have hS : IsCompact S := hpc
  have hp0 (ξ : V) (hξ : ξ ∉ S) : p ξ = 0 := by
    by_contra hne
    exact hξ (subset_closure hne)
  let k (s : (V × V) × V) := ⟪b, s.2⟫_ℝ • ((p s.2 : ℂ) * shortTimeFourierAtomSpectrum ψ s.1 s.2)
  have hLin : ContDiff ℝ ∞ (fun s : (V × V) × V => ⟪b, s.2⟫_ℝ) :=
    (innerSL ℝ b).contDiff.comp contDiff_snd
  have hk : ContDiff ℝ ∞ k := hLin.smul <|
    (Complex.ofRealCLM.contDiff.comp (hp.comp contDiff_snd)).mul (contDiff_shortTimeFourierAtomSpectrum ψ)
  obtain ⟨M, hM, hDerivative⟩ := exists_norm_fderiv_compactPhaseKernelIntegral_le (μ := phaseVol) hK hS hk
  refine ⟨M * Real.sqrt (phaseVol K).toReal * Real.sqrt (vol S).toReal, by positivity,
    fun a ha hab haK f => ?_⟩
  let g := realL2Multiplier a ha hab (shortTimeFourierIsometry ψ hψ f)
  have hg := integrableOn_shortTimeFourierPhaseCoefficient hK g
  have hgNorm : ‖g‖ ≤ ‖f‖ :=
    (norm_realL2Multiplier_apply_le ha hab _).trans_eq ((shortTimeFourierIsometry ψ hψ).norm_map f)
  obtain ⟨w, hw, hSpectrum⟩ := exists_schwartz_rootFourierBand_shortTimeAntiWick p hp hpc hb
    ψ hψ hK a ha hab haK f
  refine ⟨w, hw, fun d => ?_⟩
  let F := SchwartzMap.smulLeftCLM ℂ (fun ξ : V => ⟪b, ξ⟫_ℝ) (𝓕 w)
  have hTemperate : Function.HasTemperateGrowth (fun ξ : V => ⟪b, ξ⟫_ℝ) :=
    (innerSL ℝ b).hasTemperateGrowth
  have hF : (F : V → ℂ) = fun ξ => ∫ z in K, g z • k (z, ξ) ∂phaseVol := by
    funext ξ
    change (SchwartzMap.smulLeftCLM ℂ (fun ξ : V => ⟪b, ξ⟫_ℝ) (𝓕 w)) ξ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hTemperate, hSpectrum ξ]
    calc
      _ = ∫ z in K, ⟪b, ξ⟫_ℝ • (g z • ((p ξ : ℂ) * shortTimeFourierAtomSpectrum ψ z ξ)) ∂phaseVol :=
        (integral_smul _ _).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => smul_comm _ _ _)
  let U := rootChannelFrequencyGradientMoment b d w
  have hU (ξ : V) : U ξ = fderiv ℝ (F : V → ℂ) ξ d :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv d F ξ
  let L := ∫ z in K, ‖g z‖ ∂phaseVol
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  let cap := M * L * ‖d‖
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hPoint (ξ : V) (hξ : ξ ∈ S) : ‖U ξ‖ ≤ cap := by
    rw [hU, hF]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hDerivative g hg ξ hξ) (norm_nonneg d))
  have hZero (ξ : V) (hξ : ξ ∉ S) : U ξ = 0 := by
    have he : (F : V → ℂ) =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [(isClosed_closure : IsClosed S).isOpen_compl.mem_nhds hξ] with η hη
      simp [hF, k, hp0 η hη]
    rw [hU, he.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (0 : ℂ) ξ).fderiv, ContinuousLinearMap.zero_apply]
  let v : Signal := indicatorConstLp 2 hS.isClosed.measurableSet hS.measure_lt_top.ne (cap : ℂ)
  have hv : (v : V → ℂ) =ᵐ[vol] S.indicator (fun _ => (cap : ℂ)) := indicatorConstLp_coeFn
  have hNorm : ‖U.toLp 2 vol‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [U.coeFn_toLp 2 vol, hv] with ξ h₁ h₂
    rw [h₁, h₂]
    by_cases hξ : ξ ∈ S
    · rw [indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg hcap]
      exact hPoint ξ hξ
    · rw [indicator_of_notMem hξ, hZero ξ hξ]
  have hvNorm : ‖v‖ = cap * Real.sqrt (vol S).toReal := by
    dsimp only [v]
    rw [norm_indicatorConstLp (by norm_num) (by simp), Complex.norm_real, Real.norm_of_nonneg hcap,
      measureReal_def, Real.sqrt_eq_rpow]
    norm_num
  have hLNorm : L ≤ ‖f‖ * Real.sqrt (phaseVol K).toReal := (integral_norm_phaseCoefficient_le hK g).trans
    (mul_le_mul_of_nonneg_right hgNorm (Real.sqrt_nonneg _))
  rw [hvNorm] at hNorm
  refine hNorm.trans ?_
  calc
    cap * Real.sqrt (vol S).toReal ≤ M * (‖f‖ * Real.sqrt (phaseVol K).toReal) * ‖d‖ * Real.sqrt (vol S).toReal :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLNorm hM) (norm_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

end NavierStokes
