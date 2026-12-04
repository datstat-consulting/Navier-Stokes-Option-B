import AffineGradientExtraction

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

private abbrev gaugeStrip (k : ℕ) := Icc (-(k : ℝ)) 0
private noncomputable abbrev gaugeStripMeasure (k : ℕ) :=
  (volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0)

set_option maxHeartbeats 1800000 in
/-- Weak stripwise limits of the frame derivative coefficients are the
    primitive increments of the same uniform frame limit on every
    bounded backward interval. -/
theorem exists_ancientGaugeDerivative_of_uniformPrimitives
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (F : ℕ → ℝ → E) (G : ℝ → E) (dF : ℕ → ℝ → E)
    (hG : ∀ k : ℕ, TendstoUniformlyOn F G atTop (gaugeStrip k))
    (hD : ∀ n k, MemLp (dF n) 2 (gaugeStripMeasure k))
    (C : ℕ → ℝ) (hC : ∀ k, ∀ᶠ n in atTop, ‖(hD n k).toLp (dF n)‖ ≤ C k)
    (hFTC : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ a b, a ∈ gaugeStrip k → b ∈ gaugeStrip k → a ≤ b →
      F n b - F n a = ∫ t in a..b, dF n t) :
    ∃ (subseq : ℕ → ℕ) (dG : ℝ → E), StrictMono subseq ∧ StronglyMeasurable dG ∧
      ∃ hD₀ : ∀ k, MemLp dG 2 (gaugeStripMeasure k),
        (∀ k (test : Lp E 2 (gaugeStripMeasure k)),
          Tendsto (fun n => ⟪test, (hD (subseq n) k).toLp (dF (subseq n))⟫_ℝ) atTop
            (𝓝 ⟪test, (hD₀ k).toLp dG⟫_ℝ)) ∧
        ∀ a b, a ≤ b → b ≤ 0 → G b - G a = ∫ t in a..b, dG t := by
  let A (k : ℕ) := Ioc (-(k : ℝ)) (0 : ℝ)
  have hA : Monotone A := fun i j hij => Ioc_subset_Ioc_left (neg_le_neg (Nat.cast_le.mpr hij))
  obtain ⟨subseq, dG, hMono, hMeas, hD₀, hWeak⟩ := exists_diagonal_weakL2_field_on_exhaustion
    (volume : Measure ℝ) A hA (fun _ => measurableSet_Ioc) dF hD C hC
  refine ⟨subseq, dG, hMono, hMeas, hD₀, hWeak, ?_⟩
  intro a b hab hb₀
  obtain ⟨k, hk⟩ := exists_nat_ge (-a)
  have ha : a ∈ gaugeStrip k := ⟨neg_le.mp hk, hab.trans hb₀⟩
  have hb : b ∈ gaugeStrip k := ⟨ha.1.trans hab, hb₀⟩
  let I := Ioc a b
  let μ := gaugeStripMeasure k
  have hI : I ⊆ A k := Ioc_subset_Ioc ha.1 hb.2
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply ext_inner_left ℝ
  intro z
  let P := I.indicator (fun _ : ℝ => z)
  have hP : MemLp P 2 μ := (memLp_const z).indicator measurableSet_Ioc
  have hObs (f : ℝ → E) (hf : MemLp f 2 μ) :
      ⟪hP.toLp P, hf.toLp f⟫_ℝ = ⟪z, ∫ t in a..b, f t⟫_ℝ := by
    have hWindow : (volume : Measure ℝ).restrict I ≤ μ := Measure.restrict_mono hI le_rfl
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hInt : IntervalIntegrable f volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hf.mono_measure hWindow).integrable (by norm_num))
    calc
      _ = ∫ t, I.indicator (fun r => ⟪z, f r⟫_ℝ) t ∂μ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hP.coeFn_toLp, hf.coeFn_toLp] with t hp ht
        rw [hp, ht]
        by_cases h : t ∈ I <;> simp [P, h]
      _ = ∫ t in a..b, ⟪z, f t⟫_ℝ := by
        rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab,
          Measure.restrict_restrict_of_subset hI]
      _ = _ := (innerSL ℝ z).intervalIntegral_comp_comm hInt
  have hIntWeak := hWeak k (hP.toLp P)
  change Tendsto (fun n => ⟪hP.toLp P, (hD (subseq n) k).toLp (dF (subseq n))⟫_ℝ) atTop
    (𝓝 ⟪hP.toLp P, (hD₀ k).toLp dG⟫_ℝ) at hIntWeak
  simp only [hObs] at hIntWeak
  have hDiff := (((hG k).tendsto_at hb).sub ((hG k).tendsto_at ha)).comp hMono.tendsto_atTop
  have hStrong := ((innerSL ℝ z).continuous.tendsto (G b - G a)).comp hDiff
  have hEq : (fun n => ⟪z, ∫ t in a..b, dF (subseq n) t⟫_ℝ) =ᶠ[atTop]
        fun n => ⟪z, F (subseq n) b - F (subseq n) a⟫_ℝ := by
    filter_upwards [hMono.tendsto_atTop.eventually (hFTC k)] with n hn
    rw [hn a b ha hb hab]
  exact tendsto_nhds_unique hStrong (hIntWeak.congr' hEq)

#print axioms exists_ancientGaugeDerivative_of_uniformPrimitives

end NavierStokes
