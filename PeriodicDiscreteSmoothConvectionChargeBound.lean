import PeriodicDiscreteSmoothConvectionTail

open scoped ENNReal

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem periodicSmoothConvectionDyadicPairFactor_sq_of_le {a b : ℤ} (hab : a ≤ b) :
    periodicSmoothConvectionDyadicPairFactor a b ^ 2 = (1 / 2 : ℝ) ^ (b - a).toNat := by
  have hA := periodicDyadicScale_pos a
  have hB := periodicDyadicScale_pos b
  rw [periodicSmoothConvectionDyadicPairFactor, max_eq_right (periodicDyadicScale_mono hab), div_pow,
    mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  calc
    _ = periodicDyadicScale a / periodicDyadicScale b := by field_simp [hB.ne']
    _ = _ := by
      change (2 : ℝ) ^ a / (2 : ℝ) ^ b = _
      have hGap : a - b = -((b - a).toNat : ℤ) := by omega
      rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), hGap, zpow_neg, zpow_natCast, ← inv_pow]
      norm_num

private theorem periodicSmoothConvectionDyadicPairFactor_comm (a b : ℤ) :
    periodicSmoothConvectionDyadicPairFactor a b = periodicSmoothConvectionDyadicPairFactor b a := by
  unfold periodicSmoothConvectionDyadicPairFactor
  rw [max_comm, mul_comm]

private theorem sum_half_pow_comp_le_two {α : Type*} (S : Finset α) (g : α → ℕ)
    (hg : Set.InjOn g S) : (∑ a ∈ S, (1 / 2 : ℝ) ^ g a) ≤ 2 := by
  have hgeo := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  calc
    _ = ∑ n ∈ S.image g, (1 / 2 : ℝ) ^ n := (Finset.sum_image hg).symm
    _ ≤ _ := (hgeo.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq (by rw [hgeo.tsum_eq]; norm_num)

/-- The input/output shell ratio is square summable, independently of
    the output shell and the truncation. -/
theorem sum_periodicSmoothConvectionDyadicPairFactor_sq_le (S : Finset ℤ) (c : ℤ) :
    (∑ a ∈ S, periodicSmoothConvectionDyadicPairFactor a c ^ 2) ≤ 4 := by
  let lower := S.filter (fun a => a ≤ c)
  let upper := S.filter (fun a => ¬ a ≤ c)
  have hLower : (∑ a ∈ lower, periodicSmoothConvectionDyadicPairFactor a c ^ 2) ≤ 2 := by
    calc
      _ = ∑ a ∈ lower, (1 / 2 : ℝ) ^ (c - a).toNat :=
        Finset.sum_congr rfl fun a ha => periodicSmoothConvectionDyadicPairFactor_sq_of_le (Finset.mem_filter.mp ha).2
      _ ≤ _ := by
        apply sum_half_pow_comp_le_two
        intro a ha b hb hab
        have ha' : a ≤ c := (Finset.mem_filter.mp ha).2
        have hb' : b ≤ c := (Finset.mem_filter.mp hb).2
        change (c - a).toNat = (c - b).toNat at hab
        omega
  have hUpper : (∑ a ∈ upper, periodicSmoothConvectionDyadicPairFactor a c ^ 2) ≤ 2 := by
    calc
      _ = ∑ a ∈ upper, (1 / 2 : ℝ) ^ (a - c).toNat := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : c ≤ a := (lt_of_not_ge (Finset.mem_filter.mp ha).2).le
        rw [periodicSmoothConvectionDyadicPairFactor_comm a c, periodicSmoothConvectionDyadicPairFactor_sq_of_le ha']
      _ ≤ _ := by
        apply sum_half_pow_comp_le_two
        intro a ha b hb hab
        have ha' : ¬ a ≤ c := (Finset.mem_filter.mp ha).2
        have hb' : ¬ b ≤ c := (Finset.mem_filter.mp hb).2
        change (a - c).toNat = (b - c).toNat at hab
        omega
  rw [← Finset.sum_filter_add_sum_filter_not S (fun a => a ≤ c)]
  exact (add_le_add hLower hUpper).trans_eq (by norm_num)

/-- The scalar coefficient power on a finite list of actual sampled labels. -/
noncomputable def periodicDiscreteConvectionLabelCoefficientPower (J : Finset GridPhase)
    (f : PeriodicMeanZeroL2) : ℝ :=
  ∑ x ∈ J, ‖periodicDyadicDiscreteGaussianIsometry f x‖ ^ 2

/-- The shell-fiber square sum equals the energy of the same labels. -/
theorem sum_sq_periodicDiscreteConvectionShellCoefficientNorm_eq (J : Finset GridPhase)
    (f : PeriodicMeanZeroL2) :
    (∑ k ∈ J.image Sigma.fst, periodicDiscreteConvectionShellCoefficientNorm J k f ^ 2) =
      periodicDiscreteConvectionLabelCoefficientPower J f := by
  let A := periodicDyadicDiscreteGaussianIsometry f
  have hShell (k : ℤ) : periodicDiscreteConvectionShellCoefficientNorm J k f ^ 2 =
      ∑ x ∈ periodicDiscreteConvectionShellLabels J k, ‖A ⟨k, x⟩‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ = ∑ k ∈ J.image Sigma.fst, ∑ x ∈ periodicDiscreteConvectionShellLabels J k, ‖A ⟨k, x⟩‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => hShell k
    _ = _ := (sum_periodicDiscreteConvection_by_shell J (fun x => ‖A x‖ ^ 2)).symm

/-- The finite label power is bounded by the full sampled frame energy. -/
theorem periodicDiscreteConvectionLabelCoefficientPower_le (J : Finset GridPhase)
    (f : PeriodicMeanZeroL2) : periodicDiscreteConvectionLabelCoefficientPower J f ≤ ‖f‖ ^ 2 := by
  let A := periodicDyadicDiscreteGaussianIsometry f
  have hSum : Summable (fun x => ‖A x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp A)
  have hNorm : (∑' x, ‖A x‖ ^ 2) = ‖f‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num) A
    simpa only [A, ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometry.norm_map] using h.symm
  exact (hSum.sum_le_tsum J (fun _ _ => sq_nonneg _)).trans_eq hNorm

/-- Sampled shell norms use the power on their actual finite input
    labels, uniformly in the output shell. -/
theorem sum_periodicDiscreteConvectionInputWeightedShellNorm_le (J : Finset GridPhase)
    (f : PeriodicMeanZeroL2) (c : ℤ) :
    (∑ a ∈ J.image Sigma.fst, periodicSmoothConvectionDyadicPairFactor a c *
      periodicDiscreteConvectionShellCoefficientNorm J a f) ≤
        2 * Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower J f) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (J.image Sigma.fst)
    (fun a => periodicSmoothConvectionDyadicPairFactor a c) (fun a => periodicDiscreteConvectionShellCoefficientNorm J a f)
  refine h.trans ?_
  have hGap := Real.sqrt_le_sqrt (sum_periodicSmoothConvectionDyadicPairFactor_sq_le (J.image Sigma.fst) c)
  rw [sum_sq_periodicDiscreteConvectionShellCoefficientNorm_eq J f]
  exact mul_le_mul_of_nonneg_right (hGap.trans_eq (by norm_num)) (Real.sqrt_nonneg _)

/-- The smooth weighted charge uses the two restricted input powers and
    only a square-root scale weight on the actual output coefficients. -/
theorem periodicDiscreteSmoothConvectionShellCharge_le_local (J₀ J₁ J₂ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    periodicDiscreteSmoothConvectionShellCharge J₀ J₁ J₂ f ≤
      4 * (∑ i : Fin 3, Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower J₀ (f 0 i))) *
        (∑ j : Fin 3, Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower J₁ (f 1 j))) *
        (∑ l : Fin 3, ∑ c ∈ J₂.image Sigma.fst, Real.sqrt (periodicDyadicScale c) *
          periodicDiscreteConvectionShellCoefficientNorm J₂ c (f 2 l)) := by
  let S₀ := J₀.image Sigma.fst
  let S₁ := J₁.image Sigma.fst
  let S₂ := J₂.image Sigma.fst
  let B₀ (i : Fin 3) (a : ℤ) := periodicDiscreteConvectionShellCoefficientNorm J₀ a (f 0 i)
  let B₁ (j : Fin 3) (b : ℤ) := periodicDiscreteConvectionShellCoefficientNorm J₁ b (f 1 j)
  let B₂ (l : Fin 3) (c : ℤ) := periodicDiscreteConvectionShellCoefficientNorm J₂ c (f 2 l)
  let O (l : Fin 3) (c : ℤ) := Real.sqrt (periodicDyadicScale c) * B₂ l c
  let P₀ (i : Fin 3) := Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower J₀ (f 0 i))
  let P₁ (j : Fin 3) := Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower J₁ (f 1 j))
  let W (a b c : ℤ) := periodicSmoothConvectionSliceWeight ![a, b, c]
  have hPol (i j l : Fin 3) :
      (∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, W a b c * (B₀ i a * B₁ j b * B₂ l c)) ≤
        (4 * P₀ i * P₁ j) * (∑ c ∈ S₂, O l c) := by
    let X (a c : ℤ) := periodicSmoothConvectionDyadicPairFactor a c * B₀ i a
    let Y (b c : ℤ) := periodicSmoothConvectionDyadicPairFactor b c * B₁ j b
    have hW (a b c : ℤ) : W a b c * (B₀ i a * B₁ j b * B₂ l c) ≤ O l c * (X a c * Y b c) := by
      have h := periodicSmoothConvectionSliceWeight_le_pairFactors (![a, b, c] : Fin 3 → ℤ)
      change W a b c ≤ Real.sqrt (periodicDyadicScale c) *
        (periodicSmoothConvectionDyadicPairFactor a c * periodicSmoothConvectionDyadicPairFactor b c) at h
      have hCoeff : 0 ≤ B₀ i a * B₁ j b * B₂ l c :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_right h hCoeff).trans_eq (by dsimp only [X, Y, O]; ring)
    calc
      _ ≤ ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, O l c * (X a c * Y b c) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hW a b c
      _ = ∑ c ∈ S₂, ∑ a ∈ S₀, ∑ b ∈ S₁, O l c * (X a c * Y b c) := by
        calc
          _ = ∑ a ∈ S₀, ∑ c ∈ S₂, ∑ b ∈ S₁, O l c * (X a c * Y b c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = ∑ c ∈ S₂, O l c * ((∑ a ∈ S₀, X a c) * (∑ b ∈ S₁, Y b c)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
      _ ≤ ∑ c ∈ S₂, (4 * P₀ i * P₁ j) * O l c := by
        refine Finset.sum_le_sum fun c _ => ?_
        have hX := sum_periodicDiscreteConvectionInputWeightedShellNorm_le J₀ (f 0 i) c
        have hY := sum_periodicDiscreteConvectionInputWeightedShellNorm_le J₁ (f 1 j) c
        change (∑ a ∈ S₀, X a c) ≤ 2 * P₀ i at hX
        change (∑ b ∈ S₁, Y b c) ≤ 2 * P₁ j at hY
        have hY₀ : 0 ≤ ∑ b ∈ S₁, Y b c := by
          apply Finset.sum_nonneg
          intro b _
          exact mul_nonneg
            (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              ((periodicDyadicScale_pos b).le.trans (le_max_left _ _))) (Real.sqrt_nonneg _)
        have hO : 0 ≤ O l c := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hXY := mul_le_mul hX hY hY₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _))
        exact (mul_le_mul_of_nonneg_left hXY hO).trans_eq (by ring)
      _ = _ := by rw [Finset.mul_sum]
  change (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
    ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, W a b c * (B₀ i a * B₁ j b * B₂ l c)) ≤ _
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, (4 * P₀ i * P₁ j) * (∑ c ∈ S₂, O l c) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hPol i j l
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
        (4 * P₀ i * P₁ j) * (∑ l : Fin 3, ∑ c ∈ S₂, O l c) := by
      simp only [Finset.mul_sum]
    _ = ∑ i : Fin 3, (4 * P₀ i * (∑ j : Fin 3, P₁ j)) *
        (∑ l : Fin 3, ∑ c ∈ S₂, O l c) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : (4 * P₀ i * (∑ j : Fin 3, P₁ j)) = ∑ j : Fin 3, 4 * P₀ i * P₁ j := by
        rw [Finset.mul_sum]
      rw [h, Finset.sum_mul]
    _ = _ := by
      change (∑ i : Fin 3, (4 * P₀ i * (∑ j : Fin 3, P₁ j)) * (∑ l : Fin 3, ∑ c ∈ S₂, O l c)) =
        4 * (∑ i : Fin 3, P₀ i) * (∑ j : Fin 3, P₁ j) * (∑ l : Fin 3, ∑ c ∈ S₂, O l c)
      rw [show (4 * (∑ i : Fin 3, P₀ i)) = ∑ i : Fin 3, 4 * P₀ i by rw [Finset.mul_sum]]
      simp only [Finset.sum_mul]

/-- The total signal norm also bounds each input in the smooth charge. -/
theorem periodicDiscreteSmoothConvectionShellCharge_le (J₀ J₁ J₂ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    periodicDiscreteSmoothConvectionShellCharge J₀ J₁ J₂ f ≤
      4 * (∑ i : Fin 3, ‖f 0 i‖) * (∑ j : Fin 3, ‖f 1 j‖) *
        (∑ l : Fin 3, ∑ c ∈ J₂.image Sigma.fst, Real.sqrt (periodicDyadicScale c) *
          periodicDiscreteConvectionShellCoefficientNorm J₂ c (f 2 l)) := by
  refine (periodicDiscreteSmoothConvectionShellCharge_le_local J₀ J₁ J₂ f).trans ?_
  have h (J : Finset GridPhase) (g : Fin 3 → PeriodicMeanZeroL2) :
      (∑ i : Fin 3, Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower J (g i))) ≤
        ∑ i : Fin 3, ‖g i‖ := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact (Real.sqrt_le_sqrt (periodicDiscreteConvectionLabelCoefficientPower_le J (g i))).trans_eq
      (Real.sqrt_sq (norm_nonneg _))
  have h₁ : 0 ≤ ∑ i : Fin 3, Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower J₁ (f 1 i)) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hNorm₀ : 0 ≤ 4 * (∑ i : Fin 3, ‖f 0 i‖) := by positivity
  have hReceiver : 0 ≤ ∑ l : Fin 3, ∑ c ∈ J₂.image Sigma.fst, Real.sqrt (periodicDyadicScale c) *
      periodicDiscreteConvectionShellCoefficientNorm J₂ c (f 2 l) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (h J₀ (f 0)) (by norm_num)) (h J₁ (f 1)) h₁ hNorm₀) hReceiver

end NavierStokes
