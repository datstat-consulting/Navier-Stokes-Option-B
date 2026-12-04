import PeriodicDiscreteSmoothConvectionCollarBound

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- A fixed output-label split partitions the same signed selected work. -/
theorem periodicDiscreteWeightedConvectionSelected_eq_add_output_sdiff
    (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ) (J₀ J₁ J₂ A : Finset GridPhase) (hA : A ⊆ J₂)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : GridPhase → GridPhase → GridPhase → ℂ) :
    periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f w =
      periodicDiscreteWeightedConvectionSelected E p J₀ J₁ A f w +
        periodicDiscreteWeightedConvectionSelected E p J₀ J₁ (J₂ \ A) f w := by
  simp only [periodicDiscreteWeightedConvectionSelected, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [add_comm, Finset.sum_sdiff hA]

private theorem periodicDiscreteSmoothConvectionReceiverShellNorm_nonneg
    (J : Finset GridPhase) (f : Fin 3 → PeriodicMeanZeroL2) :
    0 ≤ periodicDiscreteSmoothConvectionReceiverShellNorm J f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The phase tail and the output-anchor tail are errors on the same
    signed finite work, with the same padded modes and Fourier symbols. -/
theorem norm_sub_periodicDiscreteSmoothConvectionSelected_anchorNear_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (J : Fin 3 → Finset ℤ),
      (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ∀ (J₀ J₁ J₂ A : Finset GridPhase), A ⊆ J₂ →
      (∀ z ∈ J₀, 0 ≤ z.1) → (∀ z ∈ J₁, 0 ≤ z.1) → (∀ z ∈ J₂, 0 ≤ z.1) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) {L : ℝ}, 0 ≤ L →
      ∀ w : GridPhase → GridPhase → GridPhase → ℂ, (∀ x y z, ‖w x y z‖ ≤ 1) →
      ‖periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J) J₀ J₁ J₂ f w -
        periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J) J₀ J₁ A f
          (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0)‖ ≤
        C * (periodicDiscreteSmoothConvectionReceiverShellNorm J₂ (f 2) / (1 + L) ^ m +
          periodicDiscreteSmoothConvectionReceiverShellNorm (J₂ \ A) (f 2)) *
            ((∑ i : Fin 3, ‖f 0 i‖) * (∑ j : Fin 3, ‖f 1 j‖)) := by
  obtain ⟨B, hB, hPhase⟩ := norm_sub_periodicDiscreteSmoothConvectionSelected_near_le m
  obtain ⟨C, hC, hAbs⟩ := norm_periodicDiscreteSmoothConvectionSelected_le
  let D := max B C
  have hD : 0 ≤ D := hB.trans (le_max_left _ _)
  refine ⟨4 * D, mul_nonneg (by norm_num) hD, ?_⟩
  intro E J hPad J₀ J₁ J₂ A hA hJ₀ hJ₁ hJ₂ f L hL w hw
  let p := periodicSmoothConvectionMultipliers J
  let near (x y z : GridPhase) := if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0
  let P₀ := ∑ i : Fin 3, ‖f 0 i‖
  let P₁ := ∑ j : Fin 3, ‖f 1 j‖
  let R := periodicDiscreteSmoothConvectionReceiverShellNorm J₂ (f 2)
  let S := periodicDiscreteSmoothConvectionReceiverShellNorm (J₂ \ A) (f 2)
  let F (O : Finset GridPhase) (v : GridPhase → GridPhase → GridPhase → ℂ) :=
    periodicDiscreteWeightedConvectionSelected E p J₀ J₁ O f v
  change ‖F J₂ w - F A near‖ ≤ 4 * D * (R / (1 + L) ^ m + S) * (P₀ * P₁)
  have hR : 0 ≤ R := periodicDiscreteSmoothConvectionReceiverShellNorm_nonneg _ _
  have hS : 0 ≤ S := periodicDiscreteSmoothConvectionReceiverShellNorm_nonneg _ _
  have hP₀ : 0 ≤ P₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hP₁ : 0 ≤ P₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hDen : 0 ≤ (1 + L) ^ m := pow_nonneg (by linarith) _
  have hNear (x y z : GridPhase) : ‖near x y z‖ ≤ 1 := by
    by_cases h : periodicDiscreteConvectionPhaseDistance x y z < L
    · simpa only [near, if_pos h] using hw x y z
    · simp only [near, if_neg h, norm_zero, zero_le_one]
  have hSplit : F J₂ near - F A near = F (J₂ \ A) near := by
    have hExact : F J₂ near = F A near + F (J₂ \ A) near :=
      periodicDiscreteWeightedConvectionSelected_eq_add_output_sdiff E p J₀ J₁ J₂ A hA f near
    rw [hExact, add_sub_cancel_left]
  have hPhaseBound : ‖F J₂ w - F J₂ near‖ ≤ 4 * D * (R / (1 + L) ^ m) * (P₀ * P₁) := by
    have h := hPhase E J hPad J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ f hL w hw
    have hCharge : periodicDiscreteSmoothConvectionShellCharge J₀ J₁ J₂ f ≤ 4 * P₀ * P₁ * R :=
      periodicDiscreteSmoothConvectionShellCharge_le J₀ J₁ J₂ f
    have hBD : B / (1 + L) ^ m ≤ D / (1 + L) ^ m := div_le_div_of_nonneg_right (le_max_left _ _) hDen
    exact (h.trans (mul_le_mul_of_nonneg_left hCharge (div_nonneg hB hDen))).trans
      ((mul_le_mul_of_nonneg_right hBD (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP₀) hP₁) hR)).trans_eq
        (by ring))
  have hAnchorBound : ‖F J₂ near - F A near‖ ≤ 4 * D * S * (P₀ * P₁) := by
    rw [hSplit]
    have h := hAbs E J hPad J₀ J₁ (J₂ \ A) hJ₀ hJ₁
      (fun z hz => hJ₂ z (Finset.mem_sdiff.mp hz).1) f near hNear
    have hCharge : periodicDiscreteSmoothConvectionShellCharge J₀ J₁ (J₂ \ A) f ≤ 4 * P₀ * P₁ * S :=
      periodicDiscreteSmoothConvectionShellCharge_le J₀ J₁ (J₂ \ A) f
    exact (h.trans (mul_le_mul_of_nonneg_left hCharge hC)).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP₀) hP₁) hS)).trans_eq (by ring))
  calc
    _ ≤ ‖F J₂ w - F J₂ near‖ + ‖F J₂ near - F A near‖ := by
      rw [← sub_add_sub_cancel (F J₂ w) (F J₂ near) (F A near)]
      exact norm_add_le _ _
    _ ≤ _ := (add_le_add hPhaseBound hAnchorBound).trans_eq (by ring)

end NavierStokes
