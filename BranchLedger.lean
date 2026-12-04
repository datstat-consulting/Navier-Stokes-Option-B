import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Scalar estimates for integrated global branch closure

The scale and payment estimates in FINAL_LASTPASS are expressed here independently
of the PDE arguments that produce the scales and the payments.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NavierStokes

def FutureMinimum (scale : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ j ≥ n, scale n ≤ scale j

/-- The future-minimum extraction works for a nonmonotone scale sequence. -/
theorem exists_futureMinimum_ge {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (start : ℕ) : ∃ n ≥ start, FutureMinimum scale n := by
  obtain ⟨B, hB⟩ := tendsto_atTop_atTop.mp hscale (scale start + 1)
  let stop := max (start + 1) B
  have hstart : start ∈ Finset.Ico start stop := by
    exact Finset.mem_Ico.mpr ⟨le_rfl, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)⟩
  obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image (Finset.Ico start stop) scale ⟨_, hstart⟩
  refine ⟨n, (Finset.mem_Ico.mp hn).1, ?_⟩
  intro j hj
  by_cases h : j < stop
  · exact hmin j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn).1.trans hj, h⟩)
  · exact (hmin start hstart).trans ((le_add_of_nonneg_right zero_le_one).trans
      (hB j ((le_max_right _ _).trans (le_of_not_gt h))))

theorem exists_futureMinimum_subsequence {scale : ℕ → ℝ}
    (hscale : Tendsto scale atTop atTop) :
    ∃ roots : ℕ → ℕ, StrictMono roots ∧ (∀ k, FutureMinimum scale (roots k)) ∧
      Monotone (scale ∘ roots) ∧ Tendsto (scale ∘ roots) atTop atTop := by
  choose next hnext hmin using exists_futureMinimum_ge hscale
  let roots : ℕ → ℕ := Nat.rec (next 0) (fun _ root => next (root + 1))
  have hr : StrictMono roots := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (hnext (roots k + 1))
  have hm (k : ℕ) : FutureMinimum scale (roots k) := by
    cases k with
    | zero => exact hmin 0
    | succ k => exact hmin (roots k + 1)
  exact ⟨roots, hr, hm, fun i j hij => hm i (roots j) (hr.monotone hij),
    hscale.comp hr.tendsto_atTop⟩

def RelativeShell (scale : ℕ → ℝ) (R : ℝ) (n m : ℕ) : Set ℕ :=
  {j | n ≤ j ∧ R ^ m * scale n ≤ scale j ∧ scale j < R ^ (m + 1) * scale n}

theorem relativeShell_finite {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (R : ℝ) (n m : ℕ) : (RelativeShell scale R n m).Finite := by
  obtain ⟨B, hB⟩ := tendsto_atTop_atTop.mp hscale (R ^ (m + 1) * scale n)
  refine (Set.finite_le_nat B).subset ?_
  intro j hj
  exact (lt_of_not_ge fun h => hj.2.2.not_ge (hB j h)).le

noncomputable def shellOccupation (scale : ℕ → ℝ) (R : ℝ) (n m : ℕ) : ℕ :=
  (RelativeShell scale R n m).ncard

private theorem exists_shell {R base a : ℝ} (hR : 1 < R) (hbase : 0 < base)
    (ha : base ≤ a) : ∃ m : ℕ, R ^ m * base ≤ a ∧ a < R ^ (m + 1) * base := by
  have hex : ∃ k : ℕ, a < R ^ k * base := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (a / base) hR
    exact ⟨k, (div_lt_iff₀ hbase).mp hk⟩
  classical
  have hfind : a < R ^ Nat.find hex * base := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro hzero
    rw [hzero, pow_zero, one_mul] at hfind
    exact hfind.not_ge ha
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨m, le_of_not_gt (Nat.find_min hex ?_), ?_⟩
  · omega
  · simpa [hm, Nat.succ_eq_add_one] using hfind

theorem exists_relativeShell {scale : ℕ → ℝ} {R : ℝ} (hR : 1 < R)
    {n j : ℕ} (hpos : 0 < scale n) (hn : FutureMinimum scale n) (hj : n ≤ j) :
    ∃ m, j ∈ RelativeShell scale R n m := by
  obtain ⟨m, hlow, hhigh⟩ := exists_shell hR hpos (hn j hj)
  exact ⟨m, hj, hlow, hhigh⟩

theorem relativeShell_disjoint {scale : ℕ → ℝ} {R : ℝ} (hR : 1 < R)
    {n : ℕ} (hpos : 0 < scale n) :
    Pairwise (fun m k => Disjoint (RelativeShell scale R n m) (RelativeShell scale R n k)) := by
  have hpow : Monotone (fun m : ℕ => R ^ m * scale n) :=
    fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR.le h) hpos.le
  intro m k hmk
  refine Set.disjoint_left.mpr fun j hjm hjk => ?_
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · exact hjm.2.2.not_ge ((hpow (Nat.succ_le_of_lt hlt)).trans hjk.2.1)
  · exact hjk.2.2.not_ge ((hpow (Nat.succ_le_of_lt hgt)).trans hjm.2.1)

/-- Bounded relative-shell occupation implies the quantitative Carleson estimate
    at the future-minimum root. -/
theorem root_tail_le_of_shellOccupation {scale : ℕ → ℝ} {R : ℝ} {n M : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hs : Summable fun j => (scale j)⁻¹) (hn : FutureMinimum scale n)
    (hM : ∀ m, shellOccupation scale R n m ≤ M) :
    scale n * (∑' j : {j : ℕ // n ≤ j}, (scale j)⁻¹) ≤ (M : ℝ) / (1 - R⁻¹) := by
  classical
  let Tail := {j : ℕ // n ≤ j}
  let Shell (m : ℕ) : Set Tail := {j | (j : ℕ) ∈ RelativeShell scale R n m}
  have hex (j : Tail) : ∃! m, j ∈ Shell m := by
    obtain ⟨m, hm⟩ := exists_relativeShell hR (hpos n) hn j.property
    refine ⟨m, hm, fun k hk => ?_⟩
    by_contra hne
    exact (Set.disjoint_left.mp (relativeShell_disjoint hR (hpos n) hne)) hk hm
  let e := Set.sigmaEquiv Shell hex
  let weight (j : Tail) := scale n * (scale j)⁻¹
  have hw : Summable weight := (hs.comp_injective Subtype.val_injective).mul_left _
  have hShell (m : ℕ) : Summable fun j : Shell m => weight j.val :=
    hw.comp_injective Subtype.val_injective
  have hnonneg : 0 ≤ weight := fun j => mul_nonneg (hpos n).le (inv_nonneg.mpr (hpos j).le)
  have hSums : Summable fun m => ∑' j : Shell m, weight j.val :=
    ((summable_partition hnonneg hex).mp hw).2
  have hpartition : (∑' j : Tail, weight j) = ∑' m, ∑' j : Shell m, weight j.val := by
    rw [← e.tsum_eq weight]
    exact Summable.tsum_sigma' hShell (hw.comp_injective e.injective)
  have hShellBound (m : ℕ) : (∑' j : Shell m, weight j.val) ≤ (M : ℝ) * (R⁻¹)^m := by
    let eqShell : Shell m ≃ RelativeShell scale R n m :=
      ⟨fun j => ⟨j.val.val, j.property⟩, fun j => ⟨⟨j.val, j.property.1⟩, j.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    letI : Fintype (RelativeShell scale R n m) := (relativeShell_finite hscale R n m).fintype
    letI : Fintype (Shell m) := Fintype.ofEquiv (RelativeShell scale R n m) eqShell.symm
    have hc : Fintype.card (Shell m) = shellOccupation scale R n m := by
      rw [Fintype.card_congr eqShell, shellOccupation, Set.ncard_eq_toFinset_card']
      simp
    rw [tsum_fintype]
    calc
      ∑ j : Shell m, weight j.val ≤ ∑ _ : Shell m, (R⁻¹)^m := by
        refine Finset.sum_le_sum fun j _ => ?_
        change scale n * (scale j.val.val)⁻¹ ≤ (R⁻¹)^m
        rw [← div_eq_mul_inv, inv_pow, inv_eq_one_div]
        exact (div_le_div_iff₀ (hpos _) (pow_pos (by linarith) _)).mpr
          (by simpa [mul_comm] using j.property.2.1)
      _ = (shellOccupation scale R n m : ℝ) * (R⁻¹)^m := by simp [hc, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (R⁻¹)^m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hM m) (by positivity)
  have hRpos : 0 < R := by linarith
  have hq : R⁻¹ < 1 := (inv_lt_one₀ hRpos).mpr hR
  have hgeom := summable_geometric_of_lt_one (inv_nonneg.mpr hRpos.le) hq
  have htail : Summable fun j : Tail => (scale j)⁻¹ := hs.comp_injective Subtype.val_injective
  calc
    scale n * (∑' j : Tail, (scale j)⁻¹) = ∑' j : Tail, weight j := (htail.tsum_mul_left _).symm
    _ = ∑' m, ∑' j : Shell m, weight j.val := hpartition
    _ ≤ ∑' m : ℕ, (M : ℝ) * (R⁻¹)^m := hSums.tsum_le_tsum hShellBound (hgeom.mul_left _)
    _ = (M : ℝ) / (1 - R⁻¹) := by
      rw [hgeom.tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hRpos.le) hq, div_eq_mul_inv]

set_option maxHeartbeats 750000 in
/-- Bounded shell occupation controls the reciprocal mass of a finite
    prefix above a relative threshold by the corresponding geometric tail. -/
theorem root_prefix_high_tail_le_of_shellOccupation {scale : ℕ → ℝ} {R : ℝ} {n M K : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hn : FutureMinimum scale n) (hM : ∀ k, shellOccupation scale R n k ≤ M)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) (hHigh : ∀ j ∈ J, R ^ K * scale n ≤ scale j) :
    (∑ j ∈ J, scale n / scale j) ≤ ((M : ℝ) / (1 - R⁻¹)) * (R⁻¹) ^ K := by
  classical
  have hex (j : ℕ) (hj : j ∈ J) : ∃ m : ℕ, j ∈ RelativeShell scale R n (m + K) := by
    obtain ⟨k, hk⟩ := exists_relativeShell hR (hpos n) hn (hJ j hj)
    have hKk : K ≤ k := by
      by_contra! h
      have hle := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR.le (Nat.succ_le_of_lt h)) (hpos n).le
      exact hk.2.2.not_ge (hle.trans (hHigh j hj))
    exact ⟨k - K, by simpa only [Nat.sub_add_cancel hKk] using hk⟩
  let shell (j : ℕ) : ℕ := if hj : j ∈ J then (hex j hj).choose else 0
  have hshell (j : ℕ) (hj : j ∈ J) : j ∈ RelativeShell scale R n (shell j + K) := by
    simpa only [shell, dif_pos hj] using (hex j hj).choose_spec
  have hRpos : 0 < R := zero_lt_one.trans hR
  let q := R⁻¹
  have hq₀ : 0 ≤ q := inv_nonneg.mpr hRpos.le
  have hq : q < 1 := (inv_lt_one₀ hRpos).mpr hR
  have hmass (k : ℕ) : (∑ j ∈ J.filter (fun j => shell j = k), scale n / scale j) ≤ (M : ℝ) * q ^ (k + K) := by
    let A := J.filter (fun j => shell j = k)
    let hHfin := relativeShell_finite hscale R n (k + K)
    let H := hHfin.toFinset
    have hin (j : ℕ) (hj : j ∈ A) : j ∈ RelativeShell scale R n (k + K) := by
      obtain ⟨hJj, hkj⟩ := Finset.mem_filter.mp hj
      exact hkj ▸ hshell j hJj
    have hcard : A.card ≤ M := by
      have hAH : A ⊆ H := fun j hj => hHfin.mem_toFinset.mpr (hin j hj)
      have hH : H.card = shellOccupation scale R n (k + K) :=
        (Set.ncard_eq_toFinset_card (RelativeShell scale R n (k + K)) hHfin).symm
      exact (Finset.card_le_card hAH).trans (hH.trans_le (hM (k + K)))
    calc
      (∑ j ∈ A, scale n / scale j) ≤ ∑ _ ∈ A, q ^ (k + K) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [show q = R⁻¹ from rfl, inv_pow, inv_eq_one_div]
        exact (div_le_div_iff₀ (hpos j) (pow_pos hRpos _)).mpr (by simpa [mul_comm] using (hin j hj).2.1)
      _ = (A.card : ℝ) * q ^ (k + K) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hq₀ _)
  let S := J.image shell
  have hpart : (∑ j ∈ J, scale n / scale j) = ∑ k ∈ S, ∑ j ∈ J.filter (fun j => shell j = k), scale n / scale j := by
    exact (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem shell hj) _).symm
  have hgeom := summable_geometric_of_lt_one hq₀ hq
  rw [hpart]
  calc
    _ ≤ ∑ k ∈ S, (M : ℝ) * q ^ (k + K) := Finset.sum_le_sum fun k _ => hmass k
    _ = ∑ k ∈ S, ((M : ℝ) * q ^ K) * q ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [add_comm k K, pow_add, mul_assoc]
    _ ≤ ∑' k : ℕ, ((M : ℝ) * q ^ K) * q ^ k :=
      (hgeom.mul_left _).sum_le_tsum S fun k _ => by positivity
    _ = _ := by
      rw [hgeom.tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq]
      change (M : ℝ) * (R⁻¹) ^ K * (1 - R⁻¹)⁻¹ = _
      rw [div_eq_mul_inv]
      ring

/-- Tube budgets on the selected high vertices inherit the geometric
    shell bound with the finite collar multiplicity. -/
theorem root_collar_mass_le_of_shellOccupation {scale : ℕ → ℝ} {R E : ℝ} {n M K C : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hn : FutureMinimum scale n) (hM : ∀ k, shellOccupation scale R n k ≤ M) (hE : 0 ≤ E)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) (hHigh : ∀ j ∈ J, R ^ K * scale n ≤ scale j)
    (mass : ℕ × Fin C → ℝ) (hbudget : ∀ i ∈ J ×ˢ Finset.univ, mass i ≤ E * (scale n / scale i.1)) :
    (∑ i ∈ J ×ˢ Finset.univ, mass i) ≤ (C : ℝ) * E * (((M : ℝ) / (1 - R⁻¹)) * (R⁻¹) ^ K) := by
  calc
    _ ≤ ∑ i ∈ J ×ˢ (Finset.univ : Finset (Fin C)), E * (scale n / scale i.1) := Finset.sum_le_sum hbudget
    _ = (C : ℝ) * E * (∑ j ∈ J, scale n / scale j) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_prefix_high_tail_le_of_shellOccupation hscale hR hpos hn hM J hJ hHigh)
      (mul_nonneg (Nat.cast_nonneg C) hE)

/-- Summing dissipation over a finite ownership prefix costs at most the
    overlap multiplicity times the total dissipation measure. -/
theorem ownership_prefix_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (owned : ℕ → Set X) (hmeas : ∀ j, MeasurableSet (owned j)) (N M : ℕ)
    (hoverlap : ∀ x, {j | j < N ∧ x ∈ owned j}.ncard ≤ M) :
    (∑ j ∈ Finset.range N, μ (owned j)) ≤ (M : ℝ≥0∞) * μ Set.univ := by
  classical
  let ind (j : ℕ) : X → ℝ≥0∞ := (owned j).indicator 1
  have hind (j : ℕ) : Measurable (ind j) := measurable_const.indicator (hmeas j)
  have hpoint (x : X) : (∑ j ∈ Finset.range N, ind j x) ≤ (M : ℝ≥0∞) := by
    let present := (Finset.range N).filter (fun j => x ∈ owned j)
    have hset : (present : Set ℕ) = {j | j < N ∧ x ∈ owned j} := by ext j; simp [present]
    have hcard : present.card ≤ M := by
      rw [← Set.ncard_coe_finset, hset]
      exact hoverlap x
    calc
      (∑ j ∈ Finset.range N, ind j x) = ∑ _ ∈ present, (1 : ℝ≥0∞) := by
        simp [present, ind, Set.indicator_apply]
      _ = (present.card : ℝ≥0∞) := by simp
      _ ≤ (M : ℝ≥0∞) := by exact_mod_cast hcard
  calc
    (∑ j ∈ Finset.range N, μ (owned j)) = ∑ j ∈ Finset.range N, ∫⁻ x, ind j x ∂μ := by
      simp only [ind, lintegral_indicator_one (hmeas _)]
    _ = ∫⁻ x, ∑ j ∈ Finset.range N, ind j x ∂μ :=
      (lintegral_finset_sum _ fun j _ => hind j).symm
    _ ≤ ∫⁻ _ : X, (M : ℝ≥0∞) ∂μ := lintegral_mono hpoint
    _ = _ := lintegral_const _

/-- The manuscript's reciprocal-wavelength bound from the finite physical budgets. -/
theorem reciprocal_budget {scale payment : ℕ → ℝ} {charge budget : ℝ}
    (hscale : ∀ j, 0 < scale j) (hcharge : 0 < charge)
    (hpay : ∀ j, charge * (scale j)⁻¹ ≤ payment j)
    (hbudget : ∀ N, ∑ j ∈ Finset.range N, payment j ≤ budget) :
    Summable (fun j => (scale j)⁻¹) ∧ (∑' j, (scale j)⁻¹) ≤ budget / charge := by
  have hnonneg (j : ℕ) : 0 ≤ (scale j)⁻¹ := inv_nonneg.mpr (hscale j).le
  have hbound (N : ℕ) : ∑ j ∈ Finset.range N, (scale j)⁻¹ ≤ budget / charge := by
    apply (le_div_iff₀' hcharge).mpr
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ => hpay j).trans (hbudget N)
  have hs := summable_of_sum_range_le hnonneg hbound
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbound⟩

theorem reciprocal_budget_of_ownership {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {scale : ℕ → ℝ} {charge : ℝ} (M : ℕ)
    (owned : ℕ → Set X) (hmeas : ∀ j, MeasurableSet (owned j))
    (hoverlap : ∀ N x, {j | j < N ∧ x ∈ owned j}.ncard ≤ M)
    (hscale : ∀ j, 0 < scale j) (hcharge : 0 < charge)
    (hpay : ∀ j, charge * (scale j)⁻¹ ≤ (μ (owned j)).toReal) :
    Summable (fun j => (scale j)⁻¹) ∧ (∑' j, (scale j)⁻¹) ≤
      (M : ℝ) * (μ Set.univ).toReal / charge := by
  refine reciprocal_budget hscale hcharge hpay fun N => ?_
  have h := ENNReal.toReal_mono (by finiteness) (ownership_prefix_le μ owned hmeas N M (hoverlap N))
  rw [ENNReal.toReal_sum (fun j _ => measure_ne_top μ (owned j)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  exact h

private theorem shellOccupation_le_of_single_root {scale : ℕ → ℝ} {R : ℝ} {n M : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : 0 < scale n)
    (hn : FutureMinimum scale n) (hM : ∀ m, shellOccupation scale R n m ≤ M)
    (r m : ℕ) : shellOccupation scale R r m ≤ n + 2 * M := by
  let a := R ^ m * scale r
  let b := max a (scale n)
  obtain ⟨k, hlow, hhigh⟩ := exists_shell hR hpos (le_max_right a (scale n))
  change R ^ k * scale n ≤ b at hlow
  change b < R ^ (k + 1) * scale n at hhigh
  let S := RelativeShell scale R n k
  let S' := RelativeShell scale R n (k + 1)
  have hf : (Set.Iio n ∪ (S ∪ S')).Finite :=
    (Set.finite_Iio n).union ((relativeShell_finite hscale R n k).union
      (relativeShell_finite hscale R n (k + 1)))
  have hsub : RelativeShell scale R r m ⊆ Set.Iio n ∪ (S ∪ S') := by
    intro j hj
    by_cases h : j < n
    · exact Or.inl h
    have hjn := le_of_not_gt h
    have hbj : b ≤ scale j := max_le hj.2.1 (hn j hjn)
    have hup : scale j < R ^ (k + 1 + 1) * scale n := calc
      scale j < R * a := by simpa [a, pow_succ, mul_left_comm, mul_assoc] using hj.2.2
      _ ≤ R * b := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      _ < R * (R ^ (k + 1) * scale n) := mul_lt_mul_of_pos_left hhigh (by linarith)
      _ = R ^ (k + 1 + 1) * scale n := by rw [pow_succ]; ring
    by_cases hmid : scale j < R ^ (k + 1) * scale n
    · exact Or.inr (Or.inl ⟨hjn, hlow.trans hbj, hmid⟩)
    · exact Or.inr (Or.inr ⟨hjn, le_of_not_gt hmid, hup⟩)
  calc
    shellOccupation scale R r m ≤ (Set.Iio n ∪ (S ∪ S')).ncard := Set.ncard_le_ncard hsub hf
    _ ≤ (Set.Iio n).ncard + (S ∪ S').ncard := Set.ncard_union_le _ _
    _ ≤ n + 2 * M := by
      rw [Set.ncard_Iio_nat, two_mul]
      exact Nat.add_le_add_left ((Set.ncard_union_le _ _).trans (Nat.add_le_add (hM k) (hM (k + 1)))) n

/-- If the occupations are unbounded, one can choose a shell on *each* successive
    future-minimum root so that the counts tend to infinity. A bound at a single
    root would bound the whole sequence, by comparing the shell boundaries. -/
theorem shellOccupation_alternative {scale : ℕ → ℝ} {R : ℝ} {roots : ℕ → ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hfuture : ∀ k, FutureMinimum scale (roots k)) :
    (∃ M : ℕ, ∀ k m, shellOccupation scale R (roots k) m ≤ M) ∨
    ∃ m : ℕ → ℕ,
      Tendsto (fun k => shellOccupation scale R (roots k) (m k)) atTop atTop := by
  classical
  by_cases h : ∃ M : ℕ, ∀ k m, shellOccupation scale R (roots k) m ≤ M
  · exact Or.inl h
  · have hlarge (k : ℕ) : ∃ m, k < shellOccupation scale R (roots k) m := by
      by_contra! hb
      exact h ⟨roots k + 2 * k, fun i j =>
        shellOccupation_le_of_single_root hscale hR (hpos _) (hfuture k) hb (roots i) j⟩
    choose m hm using hlarge
    refine Or.inr ⟨m, tendsto_atTop_atTop.mpr ?_⟩
    exact fun b => ⟨b, fun i hi => hi.trans (hm i).le⟩

/-- A finite physical budget cannot absorb arbitrarily many fresh payments of one size. -/
theorem no_uniform_payment_prefixes {floor budget : ℝ} (hfloor : 0 < floor) :
    ¬ ∀ N : ℕ, (N : ℝ) * floor ≤ budget := by
  intro h
  obtain ⟨N, hN⟩ := exists_nat_gt (budget / floor)
  exact ((div_lt_iff₀ hfloor).mp hN).not_ge (h N)

/-- Final scalar contradiction of integrated global branch closure.
    `excludeLacunary` and `recurrentPays` are the PDE inputs. -/
theorem no_surviving_scale_chain {scale payment : ℕ → ℝ} {R charge budget : ℝ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hcharge : 0 < charge) (hpay : ∀ j, charge * (scale j)⁻¹ ≤ payment j)
    (hbudget : ∀ N, ∑ j ∈ Finset.range N, payment j ≤ budget)
    (excludeLacunary : ∀ roots : ℕ → ℕ, StrictMono roots →
      (∀ k, FutureMinimum scale (roots k)) → Summable (fun j => (scale j)⁻¹) →
      (∃ M : ℕ, ∀ k m, shellOccupation scale R (roots k) m ≤ M) → False)
    (recurrentPays : ∀ roots : ℕ → ℕ, StrictMono roots →
      (∀ k, FutureMinimum scale (roots k)) →
      (∃ m : ℕ → ℕ,
        Tendsto (fun k => shellOccupation scale R (roots k) (m k)) atTop atTop) →
      ∃ floor : ℝ, 0 < floor ∧ ∀ N : ℕ, (N : ℝ) * floor ≤ budget) : False := by
  obtain ⟨roots, hmono, hfuture, _, _⟩ := exists_futureMinimum_subsequence hscale
  rcases shellOccupation_alternative hscale hR hpos hfuture with hbounded | hrecurrent
  · exact excludeLacunary roots hmono hfuture (reciprocal_budget hpos hcharge hpay hbudget).1
      hbounded
  · obtain ⟨floor, hfloor, hp⟩ := recurrentPays roots hmono hfuture hrecurrent
    exact no_uniform_payment_prefixes hfloor hp

end NavierStokes
