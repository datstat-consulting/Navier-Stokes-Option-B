import PeriodicDiscreteWeightedConvectionCollar

open scoped ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- Power in the actual analyzed input components on a finite label set. -/
noncomputable def periodicDiscreteConvectionInputPower (H : Finset GridPhase)
    (f : Fin 3 → PeriodicMeanZeroL2) : ℝ :=
  ∑ i : Fin 3, ∑ x ∈ H, ‖periodicDyadicDiscreteGaussianIsometry (f i) x‖ ^ 2

private noncomputable def periodicDiscreteWeightedNearPair (E : Finset WaveVector)
    (p : Fin 3 → WaveVector → ℂ) (w : GridPhase → GridPhase → GridPhase → ℂ) (L : ℝ)
    (i j l : Fin 3) (x y z : GridPhase) : ℂ :=
  (if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0) *
    periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l)

/-- Sum the weighted near pair-square norm against the actual output
    coefficients at their sampled anchors. -/
noncomputable def periodicDiscreteConvectionAnchorPairCharge (E : Finset WaveVector)
    (p : Fin 3 → WaveVector → ℂ) (J₀ J₁ J₂ : Finset GridPhase) (f₂ : Fin 3 → PeriodicMeanZeroL2)
    (w : GridPhase → GridPhase → GridPhase → ℂ) (L : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ z ∈ J₂,
    ‖periodicDyadicDiscreteGaussianIsometry (f₂ l) z‖ *
      Real.sqrt (∑ x ∈ periodicDiscreteConvectionInputCollar L z J₀,
        ∑ y ∈ periodicDiscreteConvectionInputCollar L z J₁,
          ‖periodicDiscreteWeightedNearPair E p w L i j l x y z‖ ^ 2)

private theorem norm_sum_nearPair_mul_le {α β : Type*} (P : Finset α) (Q : Finset β)
    (K : α → β → ℂ) (f : α → ℂ) (g : β → ℂ) :
    ‖∑ x ∈ P, ∑ y ∈ Q, K x y * (f x * g y)‖ ≤
      Real.sqrt (∑ x ∈ P, ∑ y ∈ Q, ‖K x y‖ ^ 2) *
        (Real.sqrt (∑ x ∈ P, ‖f x‖ ^ 2) * Real.sqrt (∑ y ∈ Q, ‖g y‖ ^ 2)) := by
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (P ×ˢ Q)
    (fun v => ‖K v.1 v.2‖) (fun v => ‖f v.1‖ * ‖g v.2‖)
  simp only [Finset.sum_product] at hCS
  have hProd : (∑ x ∈ P, ∑ y ∈ Q, (‖f x‖ * ‖g y‖) ^ 2) = (∑ x ∈ P, ‖f x‖ ^ 2) * (∑ y ∈ Q, ‖g y‖ ^ 2) := by
    rw [Finset.sum_mul_sum]
    simp only [mul_pow]
  rw [hProd, Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg ‖f x‖)] at hCS
  calc
    _ ≤ ∑ x ∈ P, ∑ y ∈ Q, ‖K x y‖ * (‖f x‖ * ‖g y‖) := by
      simpa only [norm_mul] using
        (norm_sum_le P (fun x => ∑ y ∈ Q, K x y * (f x * g y))).trans
          (Finset.sum_le_sum fun x _ => norm_sum_le Q (fun y => K x y * (f x * g y)))
    _ ≤ _ := hCS

private theorem periodicDiscreteConvectionInputPower_sqrt_mono (P H : Finset GridPhase) (hPH : P ⊆ H)
    (f : Fin 3 → PeriodicMeanZeroL2) (i : Fin 3) :
    Real.sqrt (∑ x ∈ P, ‖periodicDyadicDiscreteGaussianIsometry (f i) x‖ ^ 2) ≤
      Real.sqrt (periodicDiscreteConvectionInputPower H f) := by
  apply Real.sqrt_le_sqrt
  let A (j : Fin 3) (x : GridPhase) : ℝ := ‖periodicDyadicDiscreteGaussianIsometry (f j) x‖ ^ 2
  change (∑ x ∈ P, A i x) ≤ ∑ j : Fin 3, ∑ x ∈ H, A j x
  have hIncl : (∑ x ∈ P, A i x) ≤ ∑ x ∈ H, A i x :=
    Finset.sum_le_sum_of_subset_of_nonneg hPH (fun x _ _ => show 0 ≤ A i x from sq_nonneg _)
  exact hIncl.trans (Finset.single_le_sum
    (fun j _ => Finset.sum_nonneg fun x _ => show 0 ≤ A j x from sq_nonneg _) (Finset.mem_univ i))

/-- An output-anchor pair charge bounds the exact weighted near work by
    the square roots of the two localized input powers. -/
theorem norm_periodicDiscreteWeightedConvectionSelected_near_le_anchorPairCharge
    (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ) (J₀ J₁ J₂ H₀ H₁ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : GridPhase → GridPhase → GridPhase → ℂ) (L : ℝ)
    (h₀ : ∀ z ∈ J₂, periodicDiscreteConvectionInputCollar L z J₀ ⊆ H₀)
    (h₁ : ∀ z ∈ J₂, periodicDiscreteConvectionInputCollar L z J₁ ⊆ H₁) :
    ‖periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f
      (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0)‖ ≤
      periodicDiscreteConvectionAnchorPairCharge E p J₀ J₁ J₂ (f 2) w L *
        (Real.sqrt (periodicDiscreteConvectionInputPower H₀ (f 0)) *
          Real.sqrt (periodicDiscreteConvectionInputPower H₁ (f 1))) := by
  rw [periodicDiscreteWeightedConvectionSelected_near_eq_sum_inputCollar]
  let P (z : GridPhase) := periodicDiscreteConvectionInputCollar L z J₀
  let Q (z : GridPhase) := periodicDiscreteConvectionInputCollar L z J₁
  let K := periodicDiscreteWeightedNearPair E p w L
  let A (r i : Fin 3) (z : GridPhase) := periodicDyadicDiscreteGaussianIsometry (f r i) z
  let X := Real.sqrt (periodicDiscreteConvectionInputPower H₀ (f 0))
  let Y := Real.sqrt (periodicDiscreteConvectionInputPower H₁ (f 1))
  let R (i j l : Fin 3) (z : GridPhase) :=
    ‖A 2 l z‖ * Real.sqrt (∑ x ∈ P z, ∑ y ∈ Q z, ‖K i j l x y z‖ ^ 2)
  let T (i j l : Fin 3) (z : GridPhase) :=
    ∑ x ∈ P z, ∑ y ∈ Q z, K i j l x y z * (A 0 i x * A 1 j y * conj (A 2 l z))
  have hTerm (i j l : Fin 3) (z : GridPhase) (hz : z ∈ J₂) : ‖T i j l z‖ ≤ R i j l z * (X * Y) := by
    have hT : T i j l z = (∑ x ∈ P z, ∑ y ∈ Q z, K i j l x y z * (A 0 i x * A 1 j y)) *
        conj (A 2 l z) := by
      simp only [T, Finset.sum_mul, mul_assoc]
    have hPair := norm_sum_nearPair_mul_le (P z) (Q z) (fun x y => K i j l x y z) (A 0 i) (A 1 j)
    have hX := periodicDiscreteConvectionInputPower_sqrt_mono (P z) H₀ (h₀ z hz) (f 0) i
    have hY := periodicDiscreteConvectionInputPower_sqrt_mono (Q z) H₁ (h₁ z hz) (f 1) j
    have hRoot := mul_le_mul hX hY (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hT, norm_mul, Complex.norm_conj]
    calc
      _ ≤ (Real.sqrt (∑ x ∈ P z, ∑ y ∈ Q z, ‖K i j l x y z‖ ^ 2) * (X * Y)) * ‖A 2 l z‖ :=
        mul_le_mul_of_nonneg_right
          (hPair.trans (mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _))) (norm_nonneg _)
      _ = _ := by dsimp only [R]; ring
  change ‖∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ z ∈ J₂, T i j l z‖ ≤
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ z ∈ J₂, R i j l z) * (X * Y)
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ z ∈ J₂, ‖T i j l z‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => norm_sum_le _ _)))
    _ ≤ _ := by
      simp only [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
        Finset.sum_le_sum fun z hz => hTerm i j l z hz

end NavierStokes
