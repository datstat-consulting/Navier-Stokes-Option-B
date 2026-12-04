import PeriodicDiscreteSmoothConvectionChargeBound
import PeriodicDiscreteWeightedConvectionCollarPower
import PeriodicDiscreteWeightedConvectionCollarRestriction

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The receiver alone carries the remaining square-root dyadic weight. -/
noncomputable def periodicDiscreteSmoothConvectionReceiverShellNorm (J : Finset GridPhase)
    (f : Fin 3 → PeriodicMeanZeroL2) : ℝ :=
  ∑ l : Fin 3, ∑ c ∈ J.image Sigma.fst, Real.sqrt (periodicDyadicScale c) *
    periodicDiscreteConvectionShellCoefficientNorm J c (f l)

private theorem sum_sqrt_periodicDiscreteConvectionLabelCoefficientPower_le (H : Finset GridPhase)
    (f : Fin 3 → PeriodicMeanZeroL2) :
    (∑ i : Fin 3, Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower H (f i))) ≤
      Real.sqrt 3 * Real.sqrt (periodicDiscreteConvectionInputPower H f) := by
  have hSq (i : Fin 3) : (Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower H (f i))) ^ 2 =
      periodicDiscreteConvectionLabelCoefficientPower H (f i) :=
    Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg ‖periodicDyadicDiscreteGaussianIsometry (f i) x‖)
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3)) (fun _ => (1 : ℝ))
    (fun i => Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower H (f i)))
  simpa only [hSq, one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] using h

/-- The exact near work of the smooth inverse-input gates is charged to
    the actual powers on the two input collars and the weighted receiver. -/
theorem norm_periodicDiscreteSmoothConvectionSelected_near_le_localPower :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (J : Fin 3 → Finset ℤ),
      (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ∀ (J₀ J₁ J₂ H₀ H₁ : Finset GridPhase),
      (∀ z ∈ J₀, 0 ≤ z.1) → (∀ z ∈ J₁, 0 ≤ z.1) → (∀ z ∈ J₂, 0 ≤ z.1) →
      (H₀ ⊆ J₀) → (H₁ ⊆ J₁) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : GridPhase → GridPhase → GridPhase → ℂ) (L : ℝ),
      (∀ x y z, ‖w x y z‖ ≤ 1) →
      (∀ z ∈ J₂, periodicDiscreteConvectionInputCollar L z J₀ ⊆ H₀) →
      (∀ z ∈ J₂, periodicDiscreteConvectionInputCollar L z J₁ ⊆ H₁) →
      ‖periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J) J₀ J₁ J₂ f
        (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0)‖ ≤
        C * periodicDiscreteSmoothConvectionReceiverShellNorm J₂ (f 2) *
          (Real.sqrt (periodicDiscreteConvectionInputPower H₀ (f 0)) *
            Real.sqrt (periodicDiscreteConvectionInputPower H₁ (f 1))) := by
  obtain ⟨C, hC, hBound⟩ := norm_periodicDiscreteSmoothConvectionSelected_le
  refine ⟨12 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro E J hPad J₀ J₁ J₂ H₀ H₁ hJ₀ hJ₁ hJ₂ hH₀ hH₁ f w L hw h₀ h₁
  let p := periodicSmoothConvectionMultipliers J
  let near (x y z : GridPhase) := if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0
  let X := Real.sqrt (periodicDiscreteConvectionInputPower H₀ (f 0))
  let Y := Real.sqrt (periodicDiscreteConvectionInputPower H₁ (f 1))
  let Z := periodicDiscreteSmoothConvectionReceiverShellNorm J₂ (f 2)
  let A (i : Fin 3) := Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower H₀ (f 0 i))
  let B (i : Fin 3) := Real.sqrt (periodicDiscreteConvectionLabelCoefficientPower H₁ (f 1 i))
  have hNear (x y z : GridPhase) : ‖near x y z‖ ≤ 1 := by
    by_cases h : periodicDiscreteConvectionPhaseDistance x y z < L
    · simpa only [near, if_pos h] using hw x y z
    · simp only [near, if_neg h, norm_zero, zero_le_one]
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change ‖periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f
    (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0)‖ ≤
      (12 * C) * Z * (X * Y)
  rw [periodicDiscreteWeightedConvectionSelected_near_eq_restrict_inputs E p J₀ J₁ J₂ H₀ H₁ f w L hH₀ hH₁ h₀ h₁]
  calc
    _ ≤ C * periodicDiscreteSmoothConvectionShellCharge H₀ H₁ J₂ f :=
      hBound E J hPad H₀ H₁ J₂ (fun z hz => hJ₀ z (hH₀ hz)) (fun z hz => hJ₁ z (hH₁ hz)) hJ₂ f near hNear
    _ ≤ C * (4 * (∑ i : Fin 3, A i) * (∑ j : Fin 3, B j) * Z) :=
      mul_le_mul_of_nonneg_left (periodicDiscreteSmoothConvectionShellCharge_le_local H₀ H₁ J₂ f) hC
    _ ≤ C * (4 * (Real.sqrt 3 * X) * (Real.sqrt 3 * Y) * Z) := by
      have hX : (∑ i : Fin 3, A i) ≤ Real.sqrt 3 * X :=
        sum_sqrt_periodicDiscreteConvectionLabelCoefficientPower_le H₀ (f 0)
      have hY : (∑ j : Fin 3, B j) ≤ Real.sqrt 3 * Y :=
        sum_sqrt_periodicDiscreteConvectionLabelCoefficientPower_le H₁ (f 1)
      have hB : 0 ≤ ∑ j : Fin 3, B j := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hX₀ : 0 ≤ 4 * (Real.sqrt 3 * X) := mul_nonneg (by norm_num)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hX (by norm_num)) hY hB hX₀) hZ) hC
    _ = 4 * C * (Real.sqrt 3) ^ 2 * Z * (X * Y) := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

end NavierStokes
