import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Dyadic Haar functions on physical ownership intervals

The grid uses half-open cells, so every parent is the disjoint union of its
two children. Each Haar function is the normalized difference of the two
child indicators. The remaining basis vector is the normalized constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

noncomputable abbrev ownershipTimeMeasure (r s : ℝ) : Measure ℝ := volume.restrict (Ioc r s)

noncomputable abbrev OwnershipTimeL2 (r s : ℝ) := Lp ℂ 2 (ownershipTimeMeasure r s)

private instance (r s : ℝ) : IsFiniteMeasure (ownershipTimeMeasure r s) :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

abbrev DyadicTimeCellIndex := Σ n : ℕ, Fin (2 ^ n)

abbrev OwnershipTimeHaarIndex := Unit ⊕ DyadicTimeCellIndex

noncomputable def dyadicTimeBoundary (r s : ℝ) (n j : ℕ) : ℝ :=
  r + (s - r) * (j : ℝ) / (2 : ℝ) ^ n

noncomputable def dyadicTimeLength (r s : ℝ) (n : ℕ) : ℝ := (s - r) / (2 : ℝ) ^ n

noncomputable def dyadicTimeCell (r s : ℝ) (n : ℕ) (j : Fin (2 ^ n)) : Set ℝ :=
  Ioc (dyadicTimeBoundary r s n j) (dyadicTimeBoundary r s n (j + 1 : ℕ))

private theorem dyadicTimeBoundary_mono {r s : ℝ} (hrs : r ≤ s) (n : ℕ) :
    Monotone (dyadicTimeBoundary r s n) := by
  intro i j hij
  unfold dyadicTimeBoundary
  gcongr
  exact sub_nonneg.mpr hrs

@[simp] theorem dyadicTimeBoundary_zero (r s : ℝ) (n : ℕ) : dyadicTimeBoundary r s n 0 = r := by
  simp [dyadicTimeBoundary]

@[simp] theorem dyadicTimeBoundary_top (r s : ℝ) (n : ℕ) : dyadicTimeBoundary r s n (2 ^ n) = s := by
  simp only [dyadicTimeBoundary, Nat.cast_pow, Nat.cast_ofNat]
  have h : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ _ h]
  ring

private theorem dyadicTimeBoundary_succ_sub (r s : ℝ) (n j : ℕ) :
    dyadicTimeBoundary r s n (j + 1) - dyadicTimeBoundary r s n j = dyadicTimeLength r s n := by
  simp only [dyadicTimeBoundary, dyadicTimeLength, Nat.cast_add, Nat.cast_one]
  ring

private theorem dyadicTimeBoundary_double (r s : ℝ) (n j : ℕ) :
    dyadicTimeBoundary r s (n + 1) (2 * j) = dyadicTimeBoundary r s n j := by
  simp only [dyadicTimeBoundary, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  ring

private theorem dyadicTimeCell_subset {r s : ℝ} (hrs : r ≤ s) (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicTimeCell r s n j ⊆ Ioc r s := by
  refine Ioc_subset_Ioc ?_ ?_
  · simpa only [dyadicTimeBoundary_zero] using dyadicTimeBoundary_mono hrs n (Nat.zero_le j.val)
  · simpa only [dyadicTimeBoundary_top] using dyadicTimeBoundary_mono hrs n (Nat.succ_le_of_lt j.isLt)

private theorem measurableSet_dyadicTimeCell (r s : ℝ) (n : ℕ) (j : Fin (2 ^ n)) :
    MeasurableSet (dyadicTimeCell r s n j) := measurableSet_Ioc

private theorem dyadicTimeCell_disjoint {r s : ℝ} (hrs : r ≤ s) {n : ℕ} {i j : Fin (2 ^ n)} (hij : i ≠ j) :
    Disjoint (dyadicTimeCell r s n i) (dyadicTimeCell r s n j) := by
  suffices h : ∀ (i j : Fin (2 ^ n)), i < j → Disjoint (dyadicTimeCell r s n i) (dyadicTimeCell r s n j) by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · exact (h j i hgt).symm
  intro i j h
  apply Set.disjoint_left.mpr
  intro t hi hj
  exact (not_lt_of_ge (hi.2.trans (dyadicTimeBoundary_mono hrs n (Nat.succ_le_of_lt h)))) hj.1

private theorem ownershipTimeMeasure_dyadicTimeCell {r s : ℝ} (hrs : r ≤ s) (n : ℕ) (j : Fin (2 ^ n)) :
    ownershipTimeMeasure r s (dyadicTimeCell r s n j) = ENNReal.ofReal (dyadicTimeLength r s n) := by
  rw [Measure.restrict_apply (measurableSet_dyadicTimeCell r s n j), inter_eq_self_of_subset_left
    (dyadicTimeCell_subset hrs n j), dyadicTimeCell, Real.volume_Ioc, dyadicTimeBoundary_succ_sub]

def dyadicTimeLeft {n : ℕ} (j : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * j.val, by have hj := j.isLt; rw [pow_succ]; omega⟩

def dyadicTimeRight {n : ℕ} (j : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * j.val + 1, by have hj := j.isLt; rw [pow_succ]; omega⟩

private theorem dyadicTimeLeft_ne_right {n : ℕ} (i j : Fin (2 ^ n)) : dyadicTimeLeft i ≠ dyadicTimeRight j := by
  intro h
  have hv : 2 * i.val = 2 * j.val + 1 := congrArg Fin.val h
  omega

private theorem dyadicTimeLeft_injective (n : ℕ) : Function.Injective (@dyadicTimeLeft n) := by
  intro i j h
  have hv : 2 * i.val = 2 * j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

private theorem dyadicTimeRight_injective (n : ℕ) : Function.Injective (@dyadicTimeRight n) := by
  intro i j h
  have hv : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem dyadicTimeCell_children {r s : ℝ} (hrs : r ≤ s) {n : ℕ} (j : Fin (2 ^ n)) :
    dyadicTimeCell r s (n + 1) (dyadicTimeLeft j) ∪ dyadicTimeCell r s (n + 1) (dyadicTimeRight j) =
      dyadicTimeCell r s n j := by
  change Ioc (dyadicTimeBoundary r s (n + 1) (2 * j.val)) (dyadicTimeBoundary r s (n + 1) (2 * j.val + 1)) ∪
    Ioc (dyadicTimeBoundary r s (n + 1) (2 * j.val + 1)) (dyadicTimeBoundary r s (n + 1) (2 * j.val + 1 + 1)) = _
  rw [Ioc_union_Ioc_eq_Ioc (dyadicTimeBoundary_mono hrs _ (by omega)) (dyadicTimeBoundary_mono hrs _ (by omega)),
    show 2 * j.val + 1 + 1 = 2 * (j.val + 1) by omega, dyadicTimeBoundary_double, dyadicTimeBoundary_double]
  rfl

private noncomputable def ownershipTimeIndicator (r s : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    OwnershipTimeL2 r s :=
  indicatorConstLp 2 hA (measure_ne_top (ownershipTimeMeasure r s) A) (1 : ℂ)

private theorem ownershipTimeIndicator_coeFn (r s : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    (ownershipTimeIndicator r s A hA : ℝ → ℂ) =ᶠ[ae (ownershipTimeMeasure r s)] A.indicator (fun _ => 1) :=
  indicatorConstLp_coeFn

private theorem inner_ownershipTimeIndicator {r s : ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ⟪ownershipTimeIndicator r s A hA, ownershipTimeIndicator r s B hB⟫_ℂ =
      ((ownershipTimeMeasure r s).real (A ∩ B) : ℂ) := by
  have he : (fun t => ⟪ownershipTimeIndicator r s A hA t, ownershipTimeIndicator r s B hB t⟫_ℂ)
      =ᶠ[ae (ownershipTimeMeasure r s)] (A ∩ B).indicator (fun _ => 1) := by
    filter_upwards [ownershipTimeIndicator_coeFn r s A hA, ownershipTimeIndicator_coeFn r s B hB] with t ha hb
    rw [ha, hb]
    by_cases h₁ : t ∈ A <;> by_cases h₂ : t ∈ B <;> simp [h₁, h₂]
  refine (L2.inner_def _ _).trans ((integral_congr_ae he).trans ?_)
  rw [integral_indicator_const (1 : ℂ) (hA.inter hB)]
  exact Complex.real_smul.trans (mul_one _)

private theorem ownershipTimeIndicator_union {r s : ℝ} {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : Disjoint A B) :
    ownershipTimeIndicator r s (A ∪ B) (hA.union hB) =
      ownershipTimeIndicator r s A hA + ownershipTimeIndicator r s B hB := by
  apply Lp.ext
  filter_upwards [ownershipTimeIndicator_coeFn r s (A ∪ B) (hA.union hB),
    ownershipTimeIndicator_coeFn r s A hA, ownershipTimeIndicator_coeFn r s B hB,
    Lp.coeFn_add (ownershipTimeIndicator r s A hA) (ownershipTimeIndicator r s B hB)] with t h₀ h₁ h₂ hadd
  rw [h₀, hadd]
  change _ = ownershipTimeIndicator r s A hA t + ownershipTimeIndicator r s B hB t
  rw [h₁, h₂]
  exact congrFun (indicator_union_of_disjoint h _) t

noncomputable def dyadicTimeIndicator (r s : ℝ) (n : ℕ) (j : Fin (2 ^ n)) : OwnershipTimeL2 r s :=
  ownershipTimeIndicator r s (dyadicTimeCell r s n j) (measurableSet_dyadicTimeCell r s n j)

theorem dyadicTimeIndicator_children {r s : ℝ} (hrs : r ≤ s) {n : ℕ} (j : Fin (2 ^ n)) :
    dyadicTimeIndicator r s n j =
      dyadicTimeIndicator r s (n + 1) (dyadicTimeLeft j) + dyadicTimeIndicator r s (n + 1) (dyadicTimeRight j) := by
  have h := ownershipTimeIndicator_union (r := r) (s := s)
    (measurableSet_dyadicTimeCell r s (n + 1) (dyadicTimeLeft j))
    (measurableSet_dyadicTimeCell r s (n + 1) (dyadicTimeRight j))
    (dyadicTimeCell_disjoint hrs (dyadicTimeLeft_ne_right j j))
  simpa only [dyadicTimeIndicator, dyadicTimeCell_children hrs j] using h

private theorem inner_dyadicTimeIndicator {r s : ℝ} (hrs : r ≤ s) {n : ℕ} (i j : Fin (2 ^ n)) :
    ⟪dyadicTimeIndicator r s n i, dyadicTimeIndicator r s n j⟫_ℂ =
      if i = j then (dyadicTimeLength r s n : ℂ) else 0 := by
  rw [dyadicTimeIndicator, dyadicTimeIndicator, inner_ownershipTimeIndicator]
  split_ifs with h
  · subst j
    have hd : 0 ≤ dyadicTimeLength r s n := div_nonneg (sub_nonneg.mpr hrs) (by positivity)
    rw [inter_self, measureReal_def, ownershipTimeMeasure_dyadicTimeCell hrs,
      ENNReal.toReal_ofReal hd]
  · rw [(Set.disjoint_iff_inter_eq_empty.mp (dyadicTimeCell_disjoint hrs h))]
    simp

private noncomputable def dyadicTimeDifference (r s : ℝ) {n : ℕ} (j : Fin (2 ^ n)) : OwnershipTimeL2 r s :=
  dyadicTimeIndicator r s (n + 1) (dyadicTimeLeft j) - dyadicTimeIndicator r s (n + 1) (dyadicTimeRight j)

private noncomputable def normalizeTimeHaar {r s : ℝ} (length : ℝ) (f : OwnershipTimeL2 r s) :
    OwnershipTimeL2 r s :=
  Complex.ofReal (Real.sqrt length)⁻¹ • f

noncomputable def ownershipTimeHaar (r s : ℝ) : OwnershipTimeHaarIndex → OwnershipTimeL2 r s
  | Sum.inl _ => normalizeTimeHaar (s - r) (dyadicTimeIndicator r s 0 ⟨0, by decide⟩)
  | Sum.inr ⟨n, j⟩ => normalizeTimeHaar (dyadicTimeLength r s n) (dyadicTimeDifference r s j)

private noncomputable def dyadicTimeStepSpace (r s : ℝ) (n : ℕ) : Submodule ℂ (OwnershipTimeL2 r s) :=
  Submodule.span ℂ (Set.range (dyadicTimeIndicator r s n))

private theorem dyadicTimeStepSpace_mono {r s : ℝ} (hrs : r ≤ s) : Monotone (dyadicTimeStepSpace r s) := by
  apply monotone_nat_of_le_succ
  intro n
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  rw [dyadicTimeIndicator_children hrs j]
  exact Submodule.add_mem _ (Submodule.subset_span (mem_range_self _)) (Submodule.subset_span (mem_range_self _))

private theorem dyadicTimeDifference_mem_stepSpace {r s : ℝ} {n : ℕ} (j : Fin (2 ^ n)) :
    dyadicTimeDifference r s j ∈ dyadicTimeStepSpace r s (n + 1) :=
  Submodule.sub_mem _ (Submodule.subset_span (mem_range_self _)) (Submodule.subset_span (mem_range_self _))

private theorem inner_dyadicTimeDifference_indicator {r s : ℝ} (hrs : r ≤ s) {n : ℕ} (i j : Fin (2 ^ n)) :
    ⟪dyadicTimeDifference r s i, dyadicTimeIndicator r s n j⟫_ℂ = 0 := by
  rw [dyadicTimeIndicator_children hrs j, dyadicTimeDifference, inner_sub_left, inner_add_right, inner_add_right]
  simp only [inner_dyadicTimeIndicator hrs, if_neg (dyadicTimeLeft_ne_right i j),
    if_neg (Ne.symm (dyadicTimeLeft_ne_right j i)), add_zero, zero_add]
  by_cases h : i = j
  · simp [h]
  · rw [if_neg (fun hh => h (dyadicTimeLeft_injective n hh)),
      if_neg (fun hh => h (dyadicTimeRight_injective n hh)), sub_self]

private theorem dyadicTimeDifference_orthogonal_stepSpace {r s : ℝ} (hrs : r ≤ s) {n : ℕ} (i : Fin (2 ^ n)) :
    dyadicTimeDifference r s i ∈ (dyadicTimeStepSpace r s n)ᗮ := by
  rw [Submodule.mem_orthogonal']
  let L := innerSL ℂ (dyadicTimeDifference r s i)
  have hle : dyadicTimeStepSpace r s n ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact inner_dyadicTimeDifference_indicator hrs i j
  exact fun _ hx => hle hx

private theorem inner_dyadicTimeDifference_sameLevel {r s : ℝ} (hrs : r ≤ s) {n : ℕ} (i j : Fin (2 ^ n)) :
    ⟪dyadicTimeDifference r s i, dyadicTimeDifference r s j⟫_ℂ =
      if i = j then (dyadicTimeLength r s n : ℂ) else 0 := by
  simp only [dyadicTimeDifference, inner_sub_left, inner_sub_right, inner_dyadicTimeIndicator hrs,
    if_neg (dyadicTimeLeft_ne_right i j), if_neg (Ne.symm (dyadicTimeLeft_ne_right j i)), sub_zero, zero_sub, sub_neg_eq_add]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    simp only [dyadicTimeLength, pow_succ, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
    push_cast
    ring
  · rw [if_neg (fun hh => h (dyadicTimeLeft_injective n hh)),
      if_neg (fun hh => h (dyadicTimeRight_injective n hh)), if_neg h, add_zero]

private theorem inner_dyadicTimeDifference_finer {r s : ℝ} (hrs : r ≤ s) {n m : ℕ} (hnm : n < m)
    (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    ⟪dyadicTimeDifference r s i, dyadicTimeDifference r s j⟫_ℂ = 0 := by
  have h := dyadicTimeDifference_orthogonal_stepSpace hrs j
  rw [Submodule.mem_orthogonal] at h
  exact h _ (dyadicTimeStepSpace_mono hrs (Nat.succ_le_of_lt hnm) (dyadicTimeDifference_mem_stepSpace i))

private theorem inner_normalizeTimeHaar_zero {r s a b : ℝ} {f g : OwnershipTimeL2 r s}
    (h : ⟪f, g⟫_ℂ = 0) : ⟪normalizeTimeHaar a f, normalizeTimeHaar b g⟫_ℂ = 0 := by
  simp [normalizeTimeHaar, inner_smul_left, inner_smul_right, h]

private theorem inner_normalizeTimeHaar_self {r s d : ℝ} (hd : 0 < d) {f : OwnershipTimeL2 r s}
    (h : ⟪f, f⟫_ℂ = (d : ℂ)) : ⟪normalizeTimeHaar d f, normalizeTimeHaar d f⟫_ℂ = 1 := by
  have hd' : (Real.sqrt d)⁻¹ * ((Real.sqrt d)⁻¹ * d) = 1 := by
    rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
  simp only [normalizeTimeHaar, inner_smul_left, inner_smul_right, Complex.conj_ofReal, h]
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_one] using
    congrArg Complex.ofReal hd'

theorem orthonormal_ownershipTimeHaar {r s : ℝ} (hrs : r < s) :
    Orthonormal ℂ (ownershipTimeHaar r s) := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro (a | ⟨n, i⟩) (b | ⟨m, j⟩)
  · cases a
    cases b
    rw [if_pos rfl]
    exact inner_normalizeTimeHaar_self (sub_pos.mpr hrs) (by
      rw [inner_dyadicTimeIndicator hrs.le, if_pos rfl]
      simp [dyadicTimeLength])
  · rw [if_neg (by simp)]
    apply inner_normalizeTimeHaar_zero
    have h := dyadicTimeDifference_orthogonal_stepSpace hrs.le j
    rw [Submodule.mem_orthogonal] at h
    exact h _ (dyadicTimeStepSpace_mono hrs.le (Nat.zero_le m) (Submodule.subset_span (mem_range_self _)))
  · rw [if_neg (by simp)]
    apply inner_normalizeTimeHaar_zero
    have h := dyadicTimeDifference_orthogonal_stepSpace hrs.le i
    rw [Submodule.mem_orthogonal'] at h
    exact h _ (dyadicTimeStepSpace_mono hrs.le (Nat.zero_le n) (Submodule.subset_span (mem_range_self _)))
  · rcases lt_trichotomy n m with hnm | he | hmn
    · rw [if_neg (by aesop)]
      exact inner_normalizeTimeHaar_zero (inner_dyadicTimeDifference_finer hrs.le hnm i j)
    · subst m
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl]
        have hlength : 0 < dyadicTimeLength r s n := div_pos (sub_pos.mpr hrs) (by positivity)
        apply inner_normalizeTimeHaar_self hlength
        rw [inner_dyadicTimeDifference_sameLevel hrs.le, if_pos rfl]
      · rw [if_neg (by aesop)]
        apply inner_normalizeTimeHaar_zero
        rw [inner_dyadicTimeDifference_sameLevel hrs.le, if_neg hij]
    · rw [if_neg (by aesop)]
      apply inner_normalizeTimeHaar_zero
      rw [← inner_conj_symm, inner_dyadicTimeDifference_finer hrs.le hmn j i, map_zero]

private theorem dyadicTimeIndicator_inner_eq_integral {r s : ℝ} (hrs : r ≤ s) {n : ℕ} (j : Fin (2 ^ n))
    (f : OwnershipTimeL2 r s) :
    ⟪dyadicTimeIndicator r s n j, f⟫_ℂ = ∫ t in dyadicTimeCell r s n j, f t := by
  let A := dyadicTimeCell r s n j
  have hA := measurableSet_dyadicTimeCell r s n j
  have he : (fun t => ⟪dyadicTimeIndicator r s n j t, f t⟫_ℂ) =ᶠ[ae (ownershipTimeMeasure r s)]
      A.indicator (fun t => f t) := by
    filter_upwards [ownershipTimeIndicator_coeFn r s A hA] with t ht
    rw [show dyadicTimeIndicator r s n j t = _ from ht]
    by_cases h : t ∈ A <;> simp [h]
  refine (L2.inner_def _ _).trans ((integral_congr_ae he).trans ?_)
  rw [integral_indicator hA, Measure.restrict_restrict_of_subset (dyadicTimeCell_subset hrs n j)]

private theorem inner_of_normalizeTimeHaar_eq_zero {r s d : ℝ} (hd : 0 < d) {a f : OwnershipTimeL2 r s}
    (h : ⟪normalizeTimeHaar d a, f⟫_ℂ = 0) : ⟪a, f⟫_ℂ = 0 := by
  simp only [normalizeTimeHaar, inner_smul_left, Complex.conj_ofReal] at h
  have hne : Complex.ofReal ((Real.sqrt d)⁻¹) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr hd).ne'
  exact (mul_eq_zero.mp h).resolve_left hne

private theorem dyadicTimeIndicator_inner_zero_of_haar_orthogonal {r s : ℝ} (hrs : r < s)
    (f : OwnershipTimeL2 r s) (hf : ∀ w, ⟪ownershipTimeHaar r s w, f⟫_ℂ = 0)
    (n : ℕ) (j : Fin (2 ^ n)) : ⟪dyadicTimeIndicator r s n j, f⟫_ℂ = 0 := by
  induction n with
  | zero =>
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have h := j.isLt; simp at h; omega)
    rw [hj]
    exact inner_of_normalizeTimeHaar_eq_zero (sub_pos.mpr hrs) (hf (Sum.inl ()))
  | succ n ih =>
    have hj : j.val < 2 ^ n * 2 := by simpa only [pow_succ] using j.isLt
    let i : Fin (2 ^ n) := ⟨j.val / 2, by omega⟩
    have hlength : 0 < dyadicTimeLength r s n := div_pos (sub_pos.mpr hrs) (by positivity)
    have hdiff := inner_of_normalizeTimeHaar_eq_zero hlength (hf (Sum.inr ⟨n, i⟩))
    have hsum := ih i
    rw [dyadicTimeIndicator_children hrs.le i, inner_add_left] at hsum
    change ⟪dyadicTimeDifference r s i, f⟫_ℂ = 0 at hdiff
    rw [dyadicTimeDifference, inner_sub_left] at hdiff
    have hj' : j = dyadicTimeLeft i ∨ j = dyadicTimeRight i := by
      have h : j.val = 2 * (j.val / 2) ∨ j.val = 2 * (j.val / 2) + 1 := by omega
      exact h.imp Fin.ext Fin.ext
    rcases hj' with h | h <;> rw [h]
    · linear_combination (hsum + hdiff) / 2
    · linear_combination (hsum - hdiff) / 2

private theorem exists_dyadicTimeBoundary_near {r s t δ : ℝ} (hrs : r < s) (ht : t ∈ Icc r s)
    (hδ : 0 < δ) :
    ∃ n j : ℕ, j ≤ 2 ^ n ∧ dyadicTimeBoundary r s n j ∈ Icc r s ∧ dist (dyadicTimeBoundary r s n j) t < δ := by
  have hlim : Tendsto (dyadicTimeLength r s) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
    simpa only [dyadicTimeLength, div_eq_mul_inv, inv_pow, mul_zero] using h.const_mul (s - r)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 δ hδ).exists
  let P : ℝ := 2 ^ n
  let x := (t - r) * P / (s - r)
  have hP : 0 < P := by dsimp [P]; positivity
  have hd := sub_pos.mpr hrs
  have hx₀ : 0 ≤ x := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) hP.le) hd.le
  have hx : x ≤ P := (div_le_iff₀ hd).mpr (by
    simpa only [mul_comm P (s - r)] using mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 r) hP.le)
  let j := ⌊x⌋₊
  have hj : j ≤ 2 ^ n := by
    have h := (Nat.floor_le hx₀).trans hx
    exact_mod_cast (show (j : ℝ) ≤ (2 : ℝ) ^ n from h)
  refine ⟨n, j, hj, ⟨?_, ?_⟩, ?_⟩
  · simpa only [dyadicTimeBoundary_zero] using dyadicTimeBoundary_mono hrs.le n (Nat.zero_le j)
  · simpa only [dyadicTimeBoundary_top] using dyadicTimeBoundary_mono hrs.le n hj
  · have hxmul : (s - r) * x = (t - r) * P := by
      dsimp only [x]
      field_simp [hd.ne']
    have hleft : (s - r) * (j : ℝ) / P ≤ t - r :=
      (div_le_iff₀ hP).mpr ((mul_le_mul_of_nonneg_left (Nat.floor_le hx₀) hd.le).trans_eq hxmul)
    have hright : t - r < (s - r) * ((j : ℝ) + 1) / P :=
      (lt_div_iff₀ hP).mpr (hxmul ▸ mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x) hd)
    have hbt : dyadicTimeBoundary r s n j ≤ t := by
      unfold dyadicTimeBoundary
      linarith only [hleft]
    have hstep : (s - r) * ((j : ℝ) + 1) / P = (s - r) * (j : ℝ) / P + dyadicTimeLength r s n := by
      dsimp only [P, dyadicTimeLength]
      ring
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hbt), neg_sub]
    rw [hstep] at hright
    unfold dyadicTimeBoundary
    linarith only [hright, hn]

private theorem ae_eq_zero_of_dyadicTimeCell_integrals {r s : ℝ} (hrs : r < s) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc r s))
    (hcell : ∀ (n : ℕ) (j : Fin (2 ^ n)), (∫ t in dyadicTimeCell r s n j, f t) = 0) :
    ∀ᵐ t ∂ownershipTimeMeasure r s, f t = 0 := by
  let F := (Ioc r s).indicator f
  have hF := hf.integrable_indicator measurableSet_Ioc
  let Φ (t : ℝ) := ∫ x in r..t, F x
  have hnode (n j : ℕ) (hj : j ≤ 2 ^ n) : Φ (dyadicTimeBoundary r s n j) = 0 := by
    induction j with
    | zero => simp [Φ]
    | succ j ih =>
      let i : Fin (2 ^ n) := ⟨j, hj⟩
      have hI : (∫ x in dyadicTimeBoundary r s n j..dyadicTimeBoundary r s n (j + 1), F x) = 0 := by
        rw [intervalIntegral.integral_of_le (dyadicTimeBoundary_mono hrs.le n (Nat.le_succ j))]
        change (∫ x in dyadicTimeCell r s n i, F x) = 0
        refine (integral_congr_ae ?_).trans (hcell n i)
        filter_upwards [ae_restrict_mem (measurableSet_dyadicTimeCell r s n i)] with x hx
        exact indicator_of_mem (dyadicTimeCell_subset hrs.le n i hx) _
      have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (a := r) (b := dyadicTimeBoundary r s n j) (c := dyadicTimeBoundary r s n (j + 1))
        hF.intervalIntegrable hF.intervalIntegrable
      change Φ (dyadicTimeBoundary r s n j) +
        (∫ x in dyadicTimeBoundary r s n j..dyadicTimeBoundary r s n (j + 1), F x) = _ at hAdd
      rw [ih (Nat.le_of_succ_le hj), hI, add_zero] at hAdd
      exact hAdd.symm
  have hcont : ContinuousOn Φ (Icc r s) := by
    simpa only [uIcc_of_le hrs.le] using
      (intervalIntegral.continuousOn_primitive_interval (a := r) (b := s) hF.integrableOn)
  have hzero (t : ℝ) (ht : t ∈ Icc r s) : Φ t = 0 := by
    by_contra hn
    have hn' : 0 < |Φ t| := abs_pos.mpr hn
    obtain ⟨δ, hδ, hm⟩ := (Metric.continuousWithinAt_iff.mp (hcont t ht)) _ hn'
    obtain ⟨n, j, hj, ht', hd⟩ := exists_dyadicTimeBoundary_near hrs ht hδ
    have hlt := hm ht' hd
    rw [hnode n j hj, Real.dist_eq, zero_sub, abs_neg] at hlt
    exact (lt_irrefl _ hlt)
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ s := by
    rw [ae_iff]
    simpa only [not_ne_iff, setOf_eq_eq_singleton] using (measure_singleton s : (volume : Measure ℝ) {s} = 0)
  filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hF.locallyIntegrable), ae_restrict_of_ae hne,
    ae_restrict_mem (measurableSet_Ioc (a := r) (b := s))] with t ht htne hmem
  have hΦ : Φ =ᶠ[𝓝 t] fun _ => 0 :=
    Filter.mem_of_superset (Ioo_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 htne)) fun x hx => hzero x (Ioo_subset_Icc_self hx)
  have hder : HasDerivAt Φ (F t) t := ht r
  have hz := hder.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hΦ)
  simpa only [F, indicator_of_mem hmem] using hz

private theorem ownershipTimeHaar_orthogonal_eq_bot {r s : ℝ} (hrs : r < s) :
    (Submodule.span ℂ (Set.range (ownershipTimeHaar r s)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have hhaar (w : OwnershipTimeHaarIndex) : ⟪ownershipTimeHaar r s w, f⟫_ℂ = 0 :=
    hf _ (Submodule.subset_span (mem_range_self _))
  have hcell (n : ℕ) (j : Fin (2 ^ n)) : (∫ t in dyadicTimeCell r s n j, f t) = 0 := by
    rw [← dyadicTimeIndicator_inner_eq_integral hrs.le]
    exact dyadicTimeIndicator_inner_zero_of_haar_orthogonal hrs f hhaar n j
  have hfi : IntegrableOn (fun t => f t) (Ioc r s) := (Lp.memLp f).integrable (by norm_num)
  have hreal (L : ℂ →L[ℝ] ℝ) : ∀ᵐ t ∂ownershipTimeMeasure r s, L (f t) = 0 := by
    refine ae_eq_zero_of_dyadicTimeCell_integrals hrs (L.integrable_comp hfi) fun n j => ?_
    rw [L.integral_comp_comm (hfi.mono_set (dyadicTimeCell_subset hrs.le n j)), hcell, map_zero]
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hreal Complex.reCLM, hreal Complex.imCLM] with t ht₁ ht₂
  exact Complex.ext (by simpa using ht₁) (by simpa using ht₂)

/-- The Haar basis of a physical ownership interval with positive length. -/
noncomputable def ownershipTimeHaarBasis {r s : ℝ} (hrs : r < s) :
    HilbertBasis OwnershipTimeHaarIndex ℂ (OwnershipTimeL2 r s) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_ownershipTimeHaar hrs) (ownershipTimeHaar_orthogonal_eq_bot hrs)

@[simp] theorem coe_ownershipTimeHaarBasis {r s : ℝ} (hrs : r < s) :
    ⇑(ownershipTimeHaarBasis hrs) = ownershipTimeHaar r s :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end NavierStokes
