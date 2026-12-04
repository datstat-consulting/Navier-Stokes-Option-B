import PeriodicRecordedAffineTerminalCenteredImages

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

/-- The half-open unit cell for exact periodization and Fourier sampling. -/
def periodizationCell (corner : Space) : Set Space :=
  {x | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}

theorem measurableSet_periodizationCell (corner : Space) : MeasurableSet (periodizationCell corner) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

private def periodizationTranslatedCell (corner : Space) (n : WaveVector) : Set Space :=
  (fun x : Space => x - periodicCellIntegerShift n) ⁻¹' periodizationCell corner

private theorem measurableSet_periodizationTranslatedCell (corner : Space) (n : WaveVector) :
    MeasurableSet (periodizationTranslatedCell corner n) :=
  (measurableSet_periodizationCell corner).preimage (measurable_id.sub measurable_const)

private theorem pairwise_disjoint_periodizationTranslatedCell (corner : Space) :
    Pairwise (Function.onFun Disjoint (periodizationTranslatedCell corner)) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro x hn hm
  apply hnm
  funext i
  have hn' : corner i < x i - (n i : ℝ) ∧ x i - (n i : ℝ) ≤ corner i + 1 := hn i
  have hm' : corner i < x i - (m i : ℝ) ∧ x i - (m i : ℝ) ≤ corner i + 1 := hm i
  have h₁ : (n i : ℝ) < (m i : ℝ) + 1 := by linarith only [hn'.1, hm'.2]
  have h₂ : (m i : ℝ) < (n i : ℝ) + 1 := by linarith only [hm'.1, hn'.2]
  have h₁' : n i < m i + 1 := by exact_mod_cast h₁
  have h₂' : m i < n i + 1 := by exact_mod_cast h₂
  omega

private theorem iUnion_periodizationTranslatedCell (corner : Space) :
    (⋃ n, periodizationTranslatedCell corner n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let n (i : Fin 3) : ℤ := ⌈x i - corner i⌉ - 1
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change ∀ i, x i - (n i : ℝ) ∈ Ioc (corner i) (corner i + 1)
  intro i
  simp only [n, Int.cast_sub, Int.cast_one, mem_Ioc]
  exact ⟨by linarith only [Int.ceil_lt_add_one (x i - corner i)], by linarith only [Int.le_ceil (x i - corner i)]⟩

/-- The half-open cell centered at a chart point is contained in its
    radius-one-half closed cube. -/
theorem norm_sub_center_le_of_mem_periodizationCell {center x : Space}
    (hx : x ∈ periodizationCell (fun i => center i - 1 / 2)) : ‖x - center‖ ≤ 1 / 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
  intro i
  change |x i - center i| ≤ 1 / 2
  have h : center i - 1 / 2 < x i ∧ x i ≤ center i - 1 / 2 + 1 := hx i
  exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem preimage_add_shift_periodizationTranslatedCell (corner : Space) (n : WaveVector) :
    (fun x : Space => x + periodicCellIntegerShift n) ⁻¹' periodizationTranslatedCell corner n =
      periodizationCell corner := by
  ext x
  simp only [periodizationTranslatedCell, mem_preimage, add_sub_cancel_right]

/-- Integrating a physical Euclidean field splits into its integer
    translates integrated over the same half-open cell. -/
theorem integral_eq_tsum_periodizationCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : Integrable f) (corner : Space) :
    (∫ x : Space, f x) = ∑' n : WaveVector, ∫ x in periodizationCell corner, f (x + periodicCellIntegerShift n) := by
  have hsplit := integral_iUnion (measurableSet_periodizationTranslatedCell corner)
    (pairwise_disjoint_periodizationTranslatedCell corner) (hf.integrableOn (s := ⋃ n, periodizationTranslatedCell corner n))
  rw [iUnion_periodizationTranslatedCell, setIntegral_univ] at hsplit
  refine hsplit.trans (tsum_congr fun n => ?_)
  have hpres : MeasurePreserving (fun x : Space => x + periodicCellIntegerShift n) volume volume :=
    measurePreserving_add_right _ _
  have hm := setIntegral_map (μ := (volume : Measure Space)) (f := f)
    (s := periodizationTranslatedCell corner n) (measurableSet_periodizationTranslatedCell corner n)
    (by rw [hpres.map_eq]; exact hf.aestronglyMeasurable) hpres.measurable.aemeasurable
  rw [hpres.map_eq, preimage_add_shift_periodizationTranslatedCell] at hm
  exact hm

/-- The same cell tiling splits the nonnegative integral, preserving the
    absolute summability needed to interchange periodization and pairing. -/
theorem lintegral_eq_tsum_periodizationCell {f : Space → ℝ≥0∞} (hf : Measurable f) (corner : Space) :
    (∫⁻ x : Space, f x) = ∑' n : WaveVector, ∫⁻ x in periodizationCell corner, f (x + periodicCellIntegerShift n) := by
  have hsplit := lintegral_iUnion (μ := (volume : Measure Space)) (measurableSet_periodizationTranslatedCell corner)
    (pairwise_disjoint_periodizationTranslatedCell corner) (f := f)
  rw [iUnion_periodizationTranslatedCell, Measure.restrict_univ] at hsplit
  refine hsplit.trans (tsum_congr fun n => ?_)
  have hpres : MeasurePreserving (fun x : Space => x + periodicCellIntegerShift n) volume volume :=
    measurePreserving_add_right _ _
  have hr := hpres.restrict_preimage (measurableSet_periodizationTranslatedCell corner n)
  rw [preimage_add_shift_periodizationTranslatedCell] at hr
  exact (hr.lintegral_comp hf).symm

#print axioms norm_sub_center_le_of_mem_periodizationCell
#print axioms integral_eq_tsum_periodizationCell
#print axioms lintegral_eq_tsum_periodizationCell

end NavierStokes
