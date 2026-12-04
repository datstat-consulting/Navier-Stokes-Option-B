import PeriodicDiscreteWeightedConvectionTail
import PeriodicDiscreteSmoothConvectionBound

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The dyadic square-root scale ratio between an input and output shell. -/
noncomputable def periodicSmoothConvectionDyadicPairFactor (a b : ℤ) : ℝ :=
  Real.sqrt (periodicDyadicScale a) * Real.sqrt (periodicDyadicScale b) /
    max (periodicDyadicScale a) (periodicDyadicScale b)

/-- Each input shell gains a square-root ratio relative to the same
    output shell. -/
theorem periodicSmoothConvectionSliceWeight_le_pairFactors (k : Fin 3 → ℤ) :
    periodicSmoothConvectionSliceWeight k ≤
      Real.sqrt (periodicDyadicScale (k 2)) *
        (periodicSmoothConvectionDyadicPairFactor (k 0) (k 2) *
          periodicSmoothConvectionDyadicPairFactor (k 1) (k 2)) := by
  let R (r : Fin 3) := periodicDyadicScale (k r)
  let M := max (R 0) (max (R 1) (R 2))
  let N₀ := max (R 0) (R 2)
  let N₁ := max (R 1) (R 2)
  let P := Real.sqrt (R 0) * Real.sqrt (R 1) * (R 2 * Real.sqrt (R 2))
  have hR (r : Fin 3) : 0 < R r := periodicDyadicScale_pos _
  have hM₀ : R 0 ≤ M := le_max_left _ _
  have hM₁ : R 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂ : R 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 < M := (hR 0).trans_le hM₀
  have hN₀ : 0 < N₀ := (hR 0).trans_le (le_max_left _ _)
  have hN₁ : 0 < N₁ := (hR 1).trans_le (le_max_left _ _)
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (hR 2).le (Real.sqrt_nonneg _))
  have hRatio : R 2 * (N₀ * N₁) ≤ M ^ 3 := by
    exact (mul_le_mul hM₂ (mul_le_mul (max_le hM₀ hM₂) (max_le hM₁ hM₂) hN₁.le hM.le)
      (mul_nonneg hN₀.le hN₁.le) hM.le).trans_eq (by ring)
  change (Real.sqrt (R 0) * Real.sqrt (R 1) * (R 2 * (R 2 * Real.sqrt (R 2)))) / M ^ 3 ≤
    Real.sqrt (R 2) * ((Real.sqrt (R 0) * Real.sqrt (R 2) / N₀) *
      (Real.sqrt (R 1) * Real.sqrt (R 2) / N₁))
  have hFactor : Real.sqrt (R 2) * ((Real.sqrt (R 0) * Real.sqrt (R 2) / N₀) *
      (Real.sqrt (R 1) * Real.sqrt (R 2) / N₁)) = P / (N₀ * N₁) := by
    dsimp only [P]
    field_simp [hN₀.ne', hN₁.ne']
    linear_combination Real.sqrt (R 0) * Real.sqrt (R 1) * Real.sqrt (R 2) * Real.sq_sqrt (hR 2).le
  rw [hFactor]
  apply (div_le_div_iff₀ (pow_pos hM _) (mul_pos hN₀ hN₁)).mpr
  calc
    _ = P * (R 2 * (N₀ * N₁)) := by dsimp only [P]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hRatio hP

/-- The exact smooth inverse-input and output-gate charge of the sampled
    shell coefficient norms. -/
noncomputable def periodicDiscreteSmoothConvectionShellCharge (S₀ S₁ S₂ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) : ℝ :=
  periodicDiscreteWeightedConvectionShellCharge S₀ S₁ S₂ f
    (fun a b c _ _ _ => periodicSmoothConvectionSliceWeight ![a, b, c])

/-- The smooth inverse-input and output-gate interaction has the
    polynomial far debit with the sampled physical shell charge. -/
theorem norm_sub_periodicDiscreteSmoothConvectionSelected_near_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (J : Fin 3 → Finset ℤ),
      (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ∀ (S₀ S₁ S₂ : Finset GridPhase),
      (∀ z ∈ S₀, 0 ≤ z.1) → (∀ z ∈ S₁, 0 ≤ z.1) → (∀ z ∈ S₂, 0 ≤ z.1) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) {L : ℝ}, 0 ≤ L →
      ∀ w : GridPhase → GridPhase → GridPhase → ℂ, (∀ x y z, ‖w x y z‖ ≤ 1) →
      ‖periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J) S₀ S₁ S₂ f w -
        periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J) S₀ S₁ S₂ f
          (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0)‖ ≤
        C / (1 + L) ^ m * periodicDiscreteSmoothConvectionShellCharge S₀ S₁ S₂ f := by
  obtain ⟨C, hC, hFar⟩ := norm_sub_periodicDiscreteWeightedConvectionSelected_near_le m
  obtain ⟨B, hB, hEnvelope⟩ := norm_periodicDiscreteWeightedConvectionKernel_smoothGates_le (m + 16)
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro E J hPad S₀ S₁ S₂ hS₀ hS₁ hS₂ f L hL w hw
  let p := periodicSmoothConvectionMultipliers J
  let A (a b c : ℤ) (_ _ _ : Fin 3) := B * periodicSmoothConvectionSliceWeight ![a, b, c]
  have h := hFar E p S₀ S₁ S₂ hS₀ hS₁ hS₂ f hL w A hw
    (fun _ _ _ _ _ _ => mul_nonneg hB (periodicSmoothConvectionSliceWeight_nonneg _))
    (fun x y z i j l hgap => periodicDiscreteWeightedConvectionKernel_eq_zero_of_scale_gap E p (x, i) (y, j) (z, l) hgap)
    (fun x y z i j l hx hy hz => by
      let X : Fin 3 → GridPhase × Fin 3 := ![(x, i), (y, j), (z, l)]
      have hX (r : Fin 3) : 0 ≤ (X r).1.1 := by
        fin_cases r
        · exact hx
        · exact hy
        · exact hz
      exact hEnvelope E J X hX (fun i n _ hn => hPad i n hn))
  have hCharge : periodicDiscreteWeightedConvectionShellCharge S₀ S₁ S₂ f A =
      B * periodicDiscreteSmoothConvectionShellCharge S₀ S₁ S₂ f := by
    simp only [periodicDiscreteSmoothConvectionShellCharge, periodicDiscreteWeightedConvectionShellCharge,
      A, Finset.mul_sum, mul_assoc]
  exact h.trans_eq (by rw [hCharge]; ring)

private theorem periodicDiscreteSmoothConvectionSelected_zero (E : Finset WaveVector)
    (J : Fin 3 → Finset ℤ) (S₀ S₁ S₂ : Finset GridPhase) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J)
      S₀ S₁ S₂ f (fun _ _ _ => 0) = 0 := by
  simp only [periodicDiscreteWeightedConvectionSelected, zero_mul, Finset.sum_const_zero]

/-- The same shell charge controls any selector supported on far
    sampled triples. -/
theorem norm_periodicDiscreteSmoothConvectionSelected_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (J : Fin 3 → Finset ℤ),
      (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ∀ (S₀ S₁ S₂ : Finset GridPhase),
      (∀ z ∈ S₀, 0 ≤ z.1) → (∀ z ∈ S₁, 0 ≤ z.1) → (∀ z ∈ S₂, 0 ≤ z.1) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) {L : ℝ}, 0 ≤ L →
      ∀ w : GridPhase → GridPhase → GridPhase → ℂ, (∀ x y z, ‖w x y z‖ ≤ 1) →
      (∀ x y z, periodicDiscreteConvectionPhaseDistance x y z < L → w x y z = 0) →
      ‖periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J) S₀ S₁ S₂ f w‖ ≤
        C / (1 + L) ^ m * periodicDiscreteSmoothConvectionShellCharge S₀ S₁ S₂ f := by
  obtain ⟨C, hC, hBound⟩ := norm_sub_periodicDiscreteSmoothConvectionSelected_near_le m
  refine ⟨C, hC, ?_⟩
  intro E J hPad S₀ S₁ S₂ hS₀ hS₁ hS₂ f L hL w hw hFar
  have hNear : (fun x y z : GridPhase => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0) =
      fun _ _ _ => 0 := by
    funext x y z
    by_cases h : periodicDiscreteConvectionPhaseDistance x y z < L
    · rw [if_pos h, hFar x y z h]
    · exact if_neg h
  simpa only [hNear, periodicDiscreteSmoothConvectionSelected_zero, sub_zero] using
    hBound E J hPad S₀ S₁ S₂ hS₀ hS₁ hS₂ f hL w hw

/-- An absolute estimate for any selected labels and multiplier gates,
    including independent input and output collar restrictions. -/
theorem norm_periodicDiscreteSmoothConvectionSelected_le :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (J : Fin 3 → Finset ℤ),
      (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ∀ (S₀ S₁ S₂ : Finset GridPhase),
      (∀ z ∈ S₀, 0 ≤ z.1) → (∀ z ∈ S₁, 0 ≤ z.1) → (∀ z ∈ S₂, 0 ≤ z.1) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2),
      ∀ w : GridPhase → GridPhase → GridPhase → ℂ, (∀ x y z, ‖w x y z‖ ≤ 1) →
      ‖periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J) S₀ S₁ S₂ f w‖ ≤
        C * periodicDiscreteSmoothConvectionShellCharge S₀ S₁ S₂ f := by
  obtain ⟨C, hC, hBound⟩ := norm_periodicDiscreteSmoothConvectionSelected_far_le 0
  refine ⟨C, hC, ?_⟩
  intro E J hPad S₀ S₁ S₂ hS₀ hS₁ hS₂ f w hw
  have hFar (x y z : GridPhase) (h : periodicDiscreteConvectionPhaseDistance x y z < 0) : w x y z = 0 := by
    have hD : 0 ≤ periodicDiscreteConvectionPhaseDistance x y z :=
      periodicDyadicConvectionPhaseDistance_nonneg ![x.1, y.1, z.1]
        ![periodicConvectionGridPhase x, periodicConvectionGridPhase y, periodicConvectionGridPhase z]
    exact (not_lt.mpr hD h).elim
  simpa only [pow_zero, div_one] using hBound E J hPad S₀ S₁ S₂ hS₀ hS₁ hS₂ f (L := 0) le_rfl w hw hFar

/-- On a common list and with the full selector, the smooth gated sum
    is the exact finite projected convection work. -/
theorem periodicDiscreteSmoothConvectionSelected_one (E : Finset WaveVector)
    (J : Fin 3 → Finset ℤ) (hPad : ∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0)
    (S : Finset GridPhase) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    let p := periodicSmoothConvectionMultipliers J
    periodicDiscreteWeightedConvectionSelected E p S S S f (fun _ _ _ => 1) =
      periodicConvectionWork E (fun n => p 0 n • periodicDiscreteReconstructedModes S (f 0) n)
        (fun n => p 1 n • periodicDiscreteReconstructedModes S (f 1) n)
        (fun n => p 2 n • periodicDiscreteReconstructedModes S (f 2) n) := by
  intro p
  apply periodicDiscreteWeightedConvectionSelected_one
  intro n hn
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  simp only [p, periodicSmoothConvectionMultipliers, if_neg h02, periodicDyadicInverseInputMultiplier,
    hPad 0 n hn, zero_div]

end NavierStokes
