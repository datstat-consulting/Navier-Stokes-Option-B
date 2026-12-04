import PeriodicDiscreteConvectionShellSumTail
import PeriodicDiscreteConvectionShellSets
import PeriodicDiscreteConvectionExpansion

open scoped BigOperators ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The natural shell numbers occurring in a finite list of sampled labels. -/
def periodicDiscreteConvectionNaturalShells (J : Finset GridPhase) : Finset ℕ :=
  J.image (fun z => z.1.toNat)

private theorem sum_periodicDiscreteConvection_by_natural_shell {A : Type*} [AddCommMonoid A]
    (J : Finset GridPhase) (hJ : ∀ z ∈ J, 0 ≤ z.1) (F : GridPhase → A) :
    (∑ z ∈ J, F z) = ∑ k ∈ periodicDiscreteConvectionNaturalShells J,
      ∑ x ∈ periodicDiscreteConvectionShellLabels J (k : ℤ), F ⟨k, x⟩ := by
  classical
  let natCast : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hImage : J.image Sigma.fst = (periodicDiscreteConvectionNaturalShells J).map natCast := by
    ext k
    constructor
    · intro hk
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_map.mpr ⟨z.1.toNat, Finset.mem_image_of_mem _ hz,
        Int.toNat_of_nonneg (hJ z hz)⟩
    · intro hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_image.mpr ⟨z, hz, (Int.toNat_of_nonneg (hJ z hz)).symm⟩
  rw [sum_periodicDiscreteConvection_by_shell, hImage, Finset.sum_map] <;> rfl

/-- The finite selector on actual sampled labels, with fixed polarizations. -/
noncomputable def periodicDiscreteConvectionLabelBox (J₀ J₁ J₂ : Finset GridPhase)
    (e : Fin 3 → ComplexVelocity) (f g h : GridPhase → ℂ) (w : GridPhase → GridPhase → GridPhase → ℂ) : ℂ :=
  ∑ x ∈ J₀, ∑ y ∈ J₁, ∑ z ∈ J₂, w x y z *
    periodicDiscreteConvectionKernel x y z (e 0) (e 1) (e 2) * (f x * g y * h z)

/-- The square sum over the nonnegative shells of a finite coefficient
    list, with dyadic power `d` on each shell norm. -/
noncomputable def periodicDiscreteConvectionShellBudget (d : ℕ) (J : Finset GridPhase)
    (f : GridPhase → ℂ) : ℝ :=
  Real.sqrt (∑ k ∈ periodicDiscreteConvectionNaturalShells J,
    (((2 : ℝ) ^ k) ^ d * Real.sqrt (∑ x ∈ periodicDiscreteConvectionShellLabels J (k : ℤ),
      ‖f ⟨k, x⟩‖ ^ 2)) ^ 2)

/-- Group a selected finite label box into shell triples, keeping the
    exact signed coefficients and selector on every label. -/
theorem periodicDiscreteConvectionLabelBox_eq_sum_shells (J₀ J₁ J₂ : Finset GridPhase)
    (hJ₀ : ∀ z ∈ J₀, 0 ≤ z.1) (hJ₁ : ∀ z ∈ J₁, 0 ≤ z.1) (hJ₂ : ∀ z ∈ J₂, 0 ≤ z.1)
    (e : Fin 3 → ComplexVelocity) (f g h : GridPhase → ℂ) (w : GridPhase → GridPhase → GridPhase → ℂ) :
    periodicDiscreteConvectionLabelBox J₀ J₁ J₂ e f g h w =
      ∑ a ∈ periodicDiscreteConvectionNaturalShells J₀, ∑ b ∈ periodicDiscreteConvectionNaturalShells J₁,
        ∑ c ∈ periodicDiscreteConvectionNaturalShells J₂,
          periodicDiscreteConvectionShellSum ![(a : ℤ), (b : ℤ), (c : ℤ)] e
            (periodicDiscreteConvectionShellLabels J₀ (a : ℤ))
            (periodicDiscreteConvectionShellLabels J₁ (b : ℤ))
            (periodicDiscreteConvectionShellLabels J₂ (c : ℤ))
            (fun x => f ⟨a, x⟩) (fun y => g ⟨b, y⟩) (fun z => h ⟨c, z⟩)
            (fun x y z => w ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩) := by
  let S₀ := periodicDiscreteConvectionNaturalShells J₀
  let S₁ := periodicDiscreteConvectionNaturalShells J₁
  let S₂ := periodicDiscreteConvectionNaturalShells J₂
  let P (a : ℕ) := periodicDiscreteConvectionShellLabels J₀ (a : ℤ)
  let Q (b : ℕ) := periodicDiscreteConvectionShellLabels J₁ (b : ℤ)
  let U (c : ℕ) := periodicDiscreteConvectionShellLabels J₂ (c : ℤ)
  let T (x y z : GridPhase) := w x y z * periodicDiscreteConvectionKernel x y z (e 0) (e 1) (e 2) *
    (f x * g y * h z)
  change (∑ x ∈ J₀, ∑ y ∈ J₁, ∑ z ∈ J₂, T x y z) =
    ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, ∑ x ∈ P a, ∑ y ∈ Q b, ∑ z ∈ U c, T ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
  simp_rw [sum_periodicDiscreteConvection_by_natural_shell J₀ hJ₀,
    sum_periodicDiscreteConvection_by_natural_shell J₁ hJ₁,
    sum_periodicDiscreteConvection_by_natural_shell J₂ hJ₂]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ x ∈ P a, ∑ b ∈ S₁, ∑ y ∈ Q b, ∑ c ∈ S₂, ∑ z ∈ U c, T ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩) = _
  rw [Finset.sum_comm (s := P a) (t := S₁)]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ x ∈ P a, ∑ c ∈ S₂, ∑ y ∈ Q b, ∑ z ∈ U c, T ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Far debit for independent finite lists of actual sampled labels. -/
theorem norm_periodicDiscreteConvectionLabelBox_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (J₀ J₁ J₂ : Finset GridPhase),
      (∀ z ∈ J₀, 0 ≤ z.1) → (∀ z ∈ J₁, 0 ≤ z.1) → (∀ z ∈ J₂, 0 ≤ z.1) →
      ∀ (e : Fin 3 → ComplexVelocity) (f g h : GridPhase → ℂ) {L : ℝ}, 0 ≤ L →
      ∀ w : GridPhase → GridPhase → GridPhase → ℂ,
      (∀ x y z, ‖w x y z‖ ≤ 1) →
      (∀ x y z, periodicDiscreteConvectionPhaseDistance x y z < L → w x y z = 0) →
      ‖periodicDiscreteConvectionLabelBox J₀ J₁ J₂ e f g h w‖ ≤
        C * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) / (1 + L) ^ m *
          periodicDiscreteConvectionShellBudget 2 J₀ f * periodicDiscreteConvectionShellBudget 2 J₁ g *
          periodicDiscreteConvectionShellBudget 0 J₂ h := by
  obtain ⟨C, hC, hBound⟩ := norm_sum_periodicDiscreteConvectionShellSum_far_le m
  refine ⟨C, hC, ?_⟩
  intro J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ e f g h L hL w hw hFar
  rw [periodicDiscreteConvectionLabelBox_eq_sum_shells J₀ J₁ J₂ hJ₀ hJ₁ hJ₂]
  simpa only [periodicDiscreteConvectionShellBudget, pow_zero, one_mul] using
    hBound (periodicDiscreteConvectionNaturalShells J₀) (periodicDiscreteConvectionNaturalShells J₁)
      (periodicDiscreteConvectionNaturalShells J₂) e (fun a => periodicDiscreteConvectionShellLabels J₀ (a : ℤ))
      (fun b => periodicDiscreteConvectionShellLabels J₁ (b : ℤ))
      (fun c => periodicDiscreteConvectionShellLabels J₂ (c : ℤ))
      (fun a x => f ⟨a, x⟩) (fun b y => g ⟨b, y⟩) (fun c z => h ⟨c, z⟩) hL
      (fun a b c x y z => w ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩)
      (fun _ _ _ x y z => hw _ _ _) (fun _ _ _ x y z => hFar _ _ _)

/-- The signed selected work on actual analyzed component signals. -/
noncomputable def periodicDiscreteSelectedConvectionAnalysisSum (J₀ J₁ J₂ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : GridPhase → GridPhase → GridPhase → ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
    periodicDiscreteConvectionLabelBox J₀ J₁ J₂ ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
      (fun z => periodicDyadicDiscreteGaussianIsometry (f 0 i) z)
      (fun z => periodicDyadicDiscreteGaussianIsometry (f 1 j) z)
      (fun z => conj (periodicDyadicDiscreteGaussianIsometry (f 2 l) z)) w

/-- The unit selector recovers the exact signed reconstruction. -/
theorem periodicDiscreteSelectedConvectionAnalysisSum_one (J : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    periodicDiscreteSelectedConvectionAnalysisSum J J J f (fun _ _ _ => 1) =
      periodicDiscreteConvectionAnalysisSum J f := by
  let A (s i : Fin 3) (x : GridPhase) := periodicDyadicDiscreteGaussianIsometry (f s i) x
  let K (i j l : Fin 3) (x y z : GridPhase) :=
    periodicDiscreteConvectionKernel x y z (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)
  let T (i j l : Fin 3) (x y z : GridPhase) :=
    (A 0 i x * A 1 j y * conj (A 2 l z)) * K i j l x y z
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J, T i j l x y z := by
      unfold periodicDiscreteSelectedConvectionAnalysisSum periodicDiscreteConvectionLabelBox
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      change 1 * K i j l x y z * (A 0 i x * A 1 j y * conj (A 2 l z)) = T i j l x y z
      rw [one_mul]
      exact mul_comm _ _
    _ = ∑ x ∈ J, ∑ i : Fin 3, ∑ y ∈ J, ∑ j : Fin 3, ∑ z ∈ J, ∑ l : Fin 3, T i j l x y z := by
      simp only [Finset.sum_comm (s := J) (t := (Finset.univ : Finset (Fin 3)))]
    _ = _ := by
      simp only [periodicDiscreteConvectionAnalysisSum, Finset.sum_product] <;> rfl

/-- The component square budget of the actual signed analysis. -/
noncomputable def periodicDiscreteConvectionAnalysisBudget (d : ℕ) (J : Finset GridPhase)
    (f : Fin 3 → PeriodicMeanZeroL2) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (periodicDiscreteConvectionShellBudget d J
    (fun z => periodicDyadicDiscreteGaussianIsometry (f i) z)) ^ 2)

private theorem periodicDiscreteConvectionShellBudget_le_analysisBudget (d : ℕ)
    (J : Finset GridPhase) (f : Fin 3 → PeriodicMeanZeroL2) (i : Fin 3) :
    periodicDiscreteConvectionShellBudget d J (fun z => periodicDyadicDiscreteGaussianIsometry (f i) z) ≤
      periodicDiscreteConvectionAnalysisBudget d J f := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (fun j _ => sq_nonneg (periodicDiscreteConvectionShellBudget d J
    (fun z => periodicDyadicDiscreteGaussianIsometry (f j) z))) (Finset.mem_univ i)

/-- The signed analyzed work on the far labels, summed over the vector
    polarizations and independent shell square budgets. -/
theorem norm_periodicDiscreteSelectedConvectionAnalysisSum_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (J₀ J₁ J₂ : Finset GridPhase),
      (∀ z ∈ J₀, 0 ≤ z.1) → (∀ z ∈ J₁, 0 ≤ z.1) → (∀ z ∈ J₂, 0 ≤ z.1) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) {L : ℝ}, 0 ≤ L →
      ∀ w : GridPhase → GridPhase → GridPhase → ℂ,
      (∀ x y z, ‖w x y z‖ ≤ 1) →
      (∀ x y z, periodicDiscreteConvectionPhaseDistance x y z < L → w x y z = 0) →
      ‖periodicDiscreteSelectedConvectionAnalysisSum J₀ J₁ J₂ f w‖ ≤
        C / (1 + L) ^ m * periodicDiscreteConvectionAnalysisBudget 2 J₀ (f 0) *
          periodicDiscreteConvectionAnalysisBudget 2 J₁ (f 1) *
          periodicDiscreteConvectionAnalysisBudget 0 J₂ (f 2) := by
  obtain ⟨B, hB, hBound⟩ := norm_periodicDiscreteConvectionLabelBox_far_le m
  refine ⟨27 * B, mul_nonneg (by norm_num) hB, ?_⟩
  intro J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ f L hL w hw hFar
  let T (i j l : Fin 3) :=
    periodicDiscreteConvectionLabelBox J₀ J₁ J₂ ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
      (fun z => periodicDyadicDiscreteGaussianIsometry (f 0 i) z)
      (fun z => periodicDyadicDiscreteGaussianIsometry (f 1 j) z)
      (fun z => conj (periodicDyadicDiscreteGaussianIsometry (f 2 l) z)) w
  let A₀ := periodicDiscreteConvectionAnalysisBudget 2 J₀ (f 0)
  let A₁ := periodicDiscreteConvectionAnalysisBudget 2 J₁ (f 1)
  let A₂ := periodicDiscreteConvectionAnalysisBudget 0 J₂ (f 2)
  let R := B / (1 + L) ^ m
  have hR : 0 ≤ R := div_nonneg hB (pow_nonneg (by linarith) _)
  have hA₀ : 0 ≤ A₀ := Real.sqrt_nonneg _
  have hA₁ : 0 ≤ A₁ := Real.sqrt_nonneg _
  have hterm (i j l : Fin 3) : ‖T i j l‖ ≤ R * A₀ * A₁ * A₂ := by
    let f₀ (z : GridPhase) := periodicDyadicDiscreteGaussianIsometry (f 0 i) z
    let f₁ (z : GridPhase) := periodicDyadicDiscreteGaussianIsometry (f 1 j) z
    let f₂ (z : GridPhase) := periodicDyadicDiscreteGaussianIsometry (f 2 l) z
    let e : Fin 3 → ComplexVelocity := ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
    have hsingle (r : Fin 3) : ‖(Pi.single r (1 : ℂ) : ComplexVelocity)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    have he₀ : ‖e 0‖ = 1 := hsingle i
    have he₁ : ‖e 1‖ = 1 := hsingle j
    have he₂ : ‖e 2‖ = 1 := hsingle l
    have hConj : periodicDiscreteConvectionShellBudget 0 J₂ (fun z => conj (f₂ z)) =
        periodicDiscreteConvectionShellBudget 0 J₂ f₂ := by
      simp only [periodicDiscreteConvectionShellBudget, Complex.norm_conj]
    have hStep : ‖T i j l‖ ≤ R * periodicDiscreteConvectionShellBudget 2 J₀ f₀ *
        periodicDiscreteConvectionShellBudget 2 J₁ f₁ * periodicDiscreteConvectionShellBudget 0 J₂ f₂ := by
      change ‖periodicDiscreteConvectionLabelBox J₀ J₁ J₂ e f₀ f₁ (fun z => conj (f₂ z)) w‖ ≤ _
      simpa only [R, hConj, he₀, he₁, he₂, mul_one] using
        hBound J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ e f₀ f₁ (fun z => conj (f₂ z)) hL w hw hFar
    refine hStep.trans (mul_le_mul ?_ (periodicDiscreteConvectionShellBudget_le_analysisBudget 0 J₂ (f 2) l)
      (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hR hA₀) hA₁))
    refine mul_le_mul ?_ (periodicDiscreteConvectionShellBudget_le_analysisBudget 2 J₁ (f 1) j)
      (Real.sqrt_nonneg _) (mul_nonneg hR hA₀)
    exact mul_le_mul_of_nonneg_left (periodicDiscreteConvectionShellBudget_le_analysisBudget 2 J₀ (f 0) i) hR
  change ‖∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, T i j l‖ ≤
    (27 * B) / (1 + L) ^ m * A₀ * A₁ * A₂
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ‖T i j l‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _))
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _l : Fin 3, R * A₀ * A₁ * A₂ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hterm i j l
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      dsimp only [R]
      ring

/-- Removing the far labels changes the signed analyzed work by at most
    the same discrete far debit. -/
theorem norm_sub_periodicDiscreteSelectedConvectionAnalysisSum_near_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (J₀ J₁ J₂ : Finset GridPhase),
      (∀ z ∈ J₀, 0 ≤ z.1) → (∀ z ∈ J₁, 0 ≤ z.1) → (∀ z ∈ J₂, 0 ≤ z.1) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) {L : ℝ}, 0 ≤ L →
      ∀ w : GridPhase → GridPhase → GridPhase → ℂ,
      (∀ x y z, ‖w x y z‖ ≤ 1) →
      ‖periodicDiscreteSelectedConvectionAnalysisSum J₀ J₁ J₂ f w -
        periodicDiscreteSelectedConvectionAnalysisSum J₀ J₁ J₂ f
          (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0)‖ ≤
        C / (1 + L) ^ m * periodicDiscreteConvectionAnalysisBudget 2 J₀ (f 0) *
          periodicDiscreteConvectionAnalysisBudget 2 J₁ (f 1) *
          periodicDiscreteConvectionAnalysisBudget 0 J₂ (f 2) := by
  obtain ⟨C, hC, hBound⟩ := norm_periodicDiscreteSelectedConvectionAnalysisSum_far_le m
  refine ⟨C, hC, ?_⟩
  intro J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ f L hL w hw
  let near (x y z : GridPhase) := if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0
  let far (x y z : GridPhase) := if periodicDiscreteConvectionPhaseDistance x y z < L then 0 else w x y z
  have hSplit : periodicDiscreteSelectedConvectionAnalysisSum J₀ J₁ J₂ f w =
      periodicDiscreteSelectedConvectionAnalysisSum J₀ J₁ J₂ f near +
        periodicDiscreteSelectedConvectionAnalysisSum J₀ J₁ J₂ f far := by
    simp only [periodicDiscreteSelectedConvectionAnalysisSum, periodicDiscreteConvectionLabelBox,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases hDist : periodicDiscreteConvectionPhaseDistance x y z < L
    · simp only [near, far, if_pos hDist, zero_mul, add_zero]
    · simp only [near, far, if_neg hDist, zero_mul, zero_add]
  have hFar : ∀ x y z, ‖far x y z‖ ≤ 1 := by
    intro x y z
    by_cases hDist : periodicDiscreteConvectionPhaseDistance x y z < L
    · simp only [far, if_pos hDist, norm_zero, zero_le_one]
    · simpa only [far, if_neg hDist] using hw x y z
  change ‖periodicDiscreteSelectedConvectionAnalysisSum J₀ J₁ J₂ f w -
    periodicDiscreteSelectedConvectionAnalysisSum J₀ J₁ J₂ f near‖ ≤ _
  rw [hSplit, add_sub_cancel_left]
  exact hBound J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ f hL far hFar
    (fun x y z hDist => by simp only [far, if_pos hDist])

end NavierStokes
