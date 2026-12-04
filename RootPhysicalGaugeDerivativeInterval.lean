import RootPhysicalGaugeDerivativeLimit
import AffineGradientExtraction

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "Tensor" => SpatialGradientTensor
local notation "MatrixMap" => (Space →L[ℝ] Space)
private noncomputable abbrev stripMeasure (a b : ℝ) := (volume : Measure ℝ).restrict (Ioc a b)

noncomputable abbrev rootPhysicalGaugeDerivativeCoordinate (length : ℕ → ℝ)
    (dF : ℕ → ℝ → MatrixMap) (n : ℕ) : ℝ → Tensor :=
  (Icc (-(length n)) 0).indicator (fun t => spatialGradientTensorEquiv (dF n t))

set_option maxHeartbeats 1200000 in
/-- The derivative coordinates on an integer exhaustion also represent the
    physical gauge derivatives on every fixed finite backward interval. -/
theorem exists_rootPhysicalGaugeDerivative_weak_on_interval
    {length : ℕ → ℝ} (hLength : Tendsto length atTop atTop)
    (dF : ℕ → ℝ → MatrixMap) (dG : ℝ → Tensor) (B : ℕ → ℝ)
    (hDcap : ∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ t ∈ Icc (-(k : ℝ)) 0, ‖dF n t‖ ≤ B k)
    (hD : ∀ n k : ℕ, MemLp (rootPhysicalGaugeDerivativeCoordinate length dF n) 2
      (stripMeasure (-(k : ℝ)) 0))
    (hD₀ : ∀ k : ℕ, MemLp dG 2 (stripMeasure (-(k : ℝ)) 0))
    (hWeak : ∀ k : ℕ, ∀ test : Lp Tensor 2 (stripMeasure (-(k : ℝ)) 0),
      Tendsto (fun n => ⟪test, (hD n k).toLp (rootPhysicalGaugeDerivativeCoordinate length dF n)⟫_ℝ)
        atTop (𝓝 ⟪test, (hD₀ k).toLp dG⟫_ℝ))
    {a b : ℝ} (hb : b ≤ 0) :
    let μ := stripMeasure a b
    ∃ (d : ℕ → Lp Tensor 2 μ) (d₀ : Lp Tensor 2 μ) (M : ℝ),
      (∀ᶠ n in atTop, ‖d n‖ ≤ M) ∧
      (∀ test : Lp Tensor 2 μ, Tendsto (fun n => ⟪test, d n⟫_ℝ) atTop (𝓝 ⟪test, d₀⟫_ℝ)) ∧
      (∀ᶠ n in atTop, ∀ᵐ t ∂μ, dF n t = spatialGradientTensorEquiv.symm (d n t)) ∧
      (∀ᵐ t ∂μ, spatialGradientTensorEquiv.symm (dG t) = spatialGradientTensorEquiv.symm (d₀ t)) := by
  intro μ
  obtain ⟨k, hk⟩ := exists_nat_ge (-a)
  have hWindow : Ioc a b ⊆ Ioc (-(k : ℝ)) 0 := Ioc_subset_Ioc (neg_le.mp hk) hb
  have hμ : μ ≤ stripMeasure (-(k : ℝ)) 0 := Measure.restrict_mono_set _ hWindow
  let D := rootPhysicalGaugeDerivativeCoordinate length dF
  let e := spatialGradientTensorEquiv
  let hMem (n : ℕ) := (hD n k).mono_measure hμ
  let hMem₀ := (hD₀ k).mono_measure hμ
  let d (n : ℕ) := (hMem n).toLp (D n)
  let d₀ := hMem₀.toLp dG
  let C := ‖e.toContinuousLinearMap‖ * B k
  let M := ((μ univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal C).toReal
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hTop : (μ univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal C ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top μ univ))
      ENNReal.ofReal_ne_top
  have hCoord : ∀ᶠ n in atTop, ∀ᵐ t ∂μ, D n t = e (dF n t) ∧ ‖D n t‖ ≤ C := by
    filter_upwards [tendsto_atTop.mp hLength (k : ℝ)] with n hn
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := a) (b := b))]
      with t ht
    have ht' : t ∈ Icc (-(k : ℝ)) 0 := Ioc_subset_Icc_self (hWindow ht)
    have hval : D n t = e (dF n t) :=
      indicator_of_mem (Icc_subset_Icc_left (neg_le_neg hn) ht') _
    refine ⟨hval, ?_⟩
    rw [hval]
    exact (e.toContinuousLinearMap.le_opNorm (dF n t)).trans
      (mul_le_mul_of_nonneg_left (hDcap k n hn t ht') (norm_nonneg _))
  refine ⟨d, d₀, M, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hCoord] with n hn
    change ‖(hMem n).toLp (D n)‖ ≤ M
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hTop (eLpNorm_le_of_ae_bound (hn.mono fun _ ht => ht.2))
  · exact tendsto_weakL2_of_le_measure hμ D dG (fun n => hD n k) (hD₀ k) (hWeak k)
  · filter_upwards [hCoord] with n hn
    filter_upwards [hn, (hMem n).coeFn_toLp] with t ht heq
    rw [show d n t = D n t from heq, ht.1, e.symm_apply_apply]
  · exact hMem₀.coeFn_toLp.mono fun t ht => congrArg e.symm ht.symm

#print axioms exists_rootPhysicalGaugeDerivative_weak_on_interval

end NavierStokes
