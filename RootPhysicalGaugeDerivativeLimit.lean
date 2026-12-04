import RootAffineGaugeDerivativeLimit
import AffineMetricLp

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "Tensor" => SpatialGradientTensor

set_option maxHeartbeats 2400000 in
/-- Extract the weak derivative of the actual affine gauges on the same
    subsequence as their already convergent coefficients. On valid strips
    the tensors are precisely the derivatives of the original frames. -/
theorem exists_physicalAffineGaugeDerivative_of_uniformGauges
    {length : ℕ → ℝ} (hLength : Tendsto length atTop atTop)
    (F : ℕ → ℝ → Space ≃L[ℝ] Space) (G : ℝ → Space ≃L[ℝ] Space)
    (dF : ℕ → ℝ → Space →L[ℝ] Space) (B : ℕ → ℝ)
    (hG : ∀ k : ℕ, TendstoUniformlyOn (fun n t => (F n t).toContinuousLinearMap)
      (fun t => (G t).toContinuousLinearMap) atTop (Icc (-(k : ℝ)) 0))
    (hdF : ∀ n t, t ∈ Icc (-(length n)) 0 →
      HasDerivWithinAt (fun r => (F n r).toContinuousLinearMap) (dF n t) (Icc (-(length n)) 0) t)
    (hDcont : ∀ n, ContinuousOn (dF n) (Icc (-(length n)) 0))
    (hDcap : ∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ t ∈ Icc (-(k : ℝ)) 0, ‖dF n t‖ ≤ B k) :
    let μ (k : ℕ) := (volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0)
    let encode := spatialGradientTensorEquiv
    let D (n : ℕ) := (Icc (-(length n)) 0).indicator (fun t => encode (dF n t))
    ∃ (subseq : ℕ → ℕ) (dG : ℝ → Tensor), StrictMono subseq ∧ StronglyMeasurable dG ∧
      ∃ (hD : ∀ n k, MemLp (D n) 2 (μ k)) (hD₀ : ∀ k, MemLp dG 2 (μ k)),
        (∀ k (test : Lp Tensor 2 (μ k)),
          Tendsto (fun n => ⟪test, (hD (subseq n) k).toLp (D (subseq n))⟫_ℝ) atTop
            (𝓝 ⟪test, (hD₀ k).toLp dG⟫_ℝ)) ∧
        ∀ a b, a ≤ b → b ≤ 0 → (G b).toContinuousLinearMap - (G a).toContinuousLinearMap =
          ∫ t in a..b, encode.symm (dG t) := by
  intro μ encode D
  let J (n : ℕ) := Icc (-(length n)) (0 : ℝ)
  let e := encode.toContinuousLinearMap
  let D₀ (n : ℕ) (t : ℝ) := e (dF n t)
  have hCont (n : ℕ) : ContinuousOn (D₀ n) (J n) := e.continuous.comp_continuousOn (hDcont n)
  have hEq (n : ℕ) (t : ℝ) (ht : t ∈ J n) : D n t = D₀ n t := indicator_of_mem ht _
  have hD (n k : ℕ) : MemLp (D n) 2 (μ k) := by
    letI : IsFiniteMeasure (μ k) := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    obtain ⟨A, hA⟩ := (isCompact_Icc.image_of_continuousOn (hCont n)).isBounded.exists_norm_le
    have hMeas : AEStronglyMeasurable (D n) (μ k) := (aestronglyMeasurable_indicator_iff measurableSet_Icc).2
      ((hCont n).aestronglyMeasurable measurableSet_Icc)
    apply MemLp.of_bound hMeas (max A 0)
    exact Eventually.of_forall fun t => by
      by_cases ht : t ∈ J n
      · rw [hEq n t ht]
        exact (hA _ (mem_image_of_mem _ ht)).trans (le_max_left _ _)
      · rw [show D n t = 0 from indicator_of_notMem ht _, norm_zero]
        exact le_max_right _ _
  let C (k : ℕ) := (((μ k) univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal (‖e‖ * B k)).toReal
  have hC (k : ℕ) : ∀ᶠ n in atTop, ‖(hD n k).toLp (D n)‖ ≤ C k := by
    letI : IsFiniteMeasure (μ k) := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hTop : ((μ k) univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal (‖e‖ * B k) ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top (μ k) univ))
      ENNReal.ofReal_ne_top
    filter_upwards [tendsto_atTop.mp hLength (k : ℝ)] with n hn
    have hPoint : ∀ᵐ t ∂μ k, ‖D n t‖ ≤ ‖e‖ * B k := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := -(k : ℝ)) (b := 0))] with t ht
      have ht' : t ∈ Icc (-(k : ℝ)) 0 := Ioc_subset_Icc_self ht
      rw [hEq n t (Icc_subset_Icc_left (neg_le_neg hn) ht')]
      exact (e.le_opNorm (dF n t)).trans (mul_le_mul_of_nonneg_left (hDcap k n hn t ht') (norm_nonneg _))
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hTop (eLpNorm_le_of_ae_bound hPoint)
  let F₁ (n : ℕ) (t : ℝ) := e (F n t).toContinuousLinearMap
  let G₁ (t : ℝ) := e (G t).toContinuousLinearMap
  have hG₁ (k : ℕ) : TendstoUniformlyOn F₁ G₁ atTop (Icc (-(k : ℝ)) 0) :=
    e.uniformContinuous.comp_tendstoUniformlyOn (hG k)
  have hFTC (k : ℕ) : ∀ᶠ n in atTop, ∀ a b, a ∈ Icc (-(k : ℝ)) 0 → b ∈ Icc (-(k : ℝ)) 0 → a ≤ b →
      F₁ n b - F₁ n a = ∫ t in a..b, D n t := by
    filter_upwards [tendsto_atTop.mp hLength (k : ℝ)] with n hn a b ha hb hab
    have hSub : Icc a b ⊆ J n := Icc_subset_Icc ((neg_le_neg hn).trans ha.1) hb.2
    have hDInt : IntervalIntegrable (D₀ n) volume a b := ((hCont n).mono hSub).intervalIntegrable_of_Icc hab
    have hFc : ContinuousOn (F₁ n) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact e.continuous.comp_continuousOn (fun t ht => (hdF n t (hSub ht)).continuousWithinAt.mono hSub)
    have hm : (∫ t in a..b, D₀ n t) = F₁ n b - F₁ n a := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hFc ?_ hDInt
      intro t ht
      rw [min_eq_left hab, max_eq_right hab] at ht
      have hAt := ((hdF n t (hSub (Ioo_subset_Icc_self ht))).mono hSub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      exact e.hasFDerivAt.comp_hasDerivWithinAt t hAt.hasDerivWithinAt
    rw [← hm]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hEq n t (hSub ht)).symm
  obtain ⟨subseq, dG, hMono, hMeas, hD₀, hWeak, hPrimitive⟩ :=
    exists_ancientGaugeDerivative_of_uniformPrimitives F₁ G₁ D hG₁ hD C hC hFTC
  refine ⟨subseq, dG, hMono, hMeas, hD, hD₀, hWeak, ?_⟩
  intro a b hab hb
  obtain ⟨k, hk⟩ := exists_nat_ge (-a)
  have hSub : Ioc a b ⊆ Ioc (-(k : ℝ)) 0 := Ioc_subset_Ioc (neg_le.mp hk) hb
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hInt : IntervalIntegrable dG volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (((hD₀ k).mono_measure (Measure.restrict_mono hSub le_rfl)).integrable (by norm_num))
  calc
    _ = encode.symm (G₁ b - G₁ a) := by simp only [G₁, e, map_sub, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    _ = encode.symm (∫ t in a..b, dG t) := congrArg encode.symm (hPrimitive a b hab hb)
    _ = _ := (encode.symm.toContinuousLinearMap.intervalIntegral_comp_comm hInt).symm

#print axioms exists_physicalAffineGaugeDerivative_of_uniformGauges

end NavierStokes
