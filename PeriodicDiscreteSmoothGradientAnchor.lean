import PeriodicDiscreteSmoothConvectionAnchorError
import PeriodicDiscreteGradientSectionPower

open scoped ContDiff

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The unweighted receiver coefficient shell norm is monotone in the
    actual output lists for the same receiver. -/
theorem periodicDiscreteSmoothConvectionReceiverShellNorm_mono {A B : Finset GridPhase}
    (hAB : A ⊆ B) (f : Fin 3 → PeriodicMeanZeroL2) :
    periodicDiscreteSmoothConvectionReceiverShellNorm A f ≤ periodicDiscreteSmoothConvectionReceiverShellNorm B f := by
  have hShell (k : ℤ) : periodicDiscreteConvectionShellLabels A k ⊆ periodicDiscreteConvectionShellLabels B k := by
    intro x hx
    rw [mem_periodicDiscreteConvectionShellLabels] at hx ⊢
    exact hAB hx
  have hImage : A.image Sigma.fst ⊆ B.image Sigma.fst := Finset.image_subset_image hAB
  unfold periodicDiscreteSmoothConvectionReceiverShellNorm
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ k ∈ A.image Sigma.fst, Real.sqrt (periodicDyadicScale k) *
        periodicDiscreteConvectionShellCoefficientNorm B k (f i) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum_of_subset_of_nonneg (hShell k) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hImage (fun _ _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Both velocity slots are the gradient amplitudes of the same physical
    slice. The inverse derivatives are carried by the kernel symbols. -/
noncomputable def periodicDiscreteSmoothGradientConvectionSignals (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (u : Space → Space) (r : Fin 3 → PeriodicMeanZeroL2) :
    Fin 3 → Fin 3 → PeriodicMeanZeroL2 :=
  ![periodicDiscreteGradientSectionSignal E hE₀ u, periodicDiscreteGradientSectionSignal E hE₀ u, r]

/-- The sum of the phase and output-anchor errors is charged to the
    gradient energy of the exact slice. Its remaining near work uses the
    powers of the two actual localized gradient coefficient sets. -/
theorem exists_periodicDiscreteSmoothGradientAnchor_error_and_near_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ),
      (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ∀ (J₀ J₁ J₂ A H₀ H₁ : Finset GridPhase), A ⊆ J₂ →
      (∀ z ∈ J₀, 0 ≤ z.1) → (∀ z ∈ J₁, 0 ≤ z.1) → (∀ z ∈ J₂, 0 ≤ z.1) →
      H₀ ⊆ J₀ → H₁ ⊆ J₁ →
      ∀ {u : Space → Space}, ContDiff ℝ ∞ u → PeriodicField u → ∀ (cell : Space)
        (r : Fin 3 → PeriodicMeanZeroL2) {L scale ε amp : ℝ},
      0 ≤ L → 0 < scale → 0 ≤ ε → 0 ≤ amp → ((1 + L) ^ m)⁻¹ ≤ ε →
      periodicDiscreteSmoothConvectionReceiverShellNorm J₂ r ≤ amp / scale →
      periodicDiscreteSmoothConvectionReceiverShellNorm (J₂ \ A) r ≤ ε * (amp / scale) →
      (∀ z ∈ A, periodicDiscreteConvectionInputCollar L z J₀ ⊆ H₀) →
      (∀ z ∈ A, periodicDiscreteConvectionInputCollar L z J₁ ⊆ H₁) →
      let f := periodicDiscreteSmoothGradientConvectionSignals E hE₀ u r
      let p := periodicSmoothConvectionMultipliers J
      let full := periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f (fun _ _ _ => 1)
      let near := periodicDiscreteWeightedConvectionSelected E p J₀ J₁ A f
        (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then 1 else 0)
      ‖full - near‖ ≤ C * (ε * (amp / scale)) * cellIntegral cell (gradientSquared u) ∧
      ‖near‖ ≤ C * (amp / scale) *
        (Real.sqrt (periodicDiscreteConvectionInputPower H₀ (f 0)) *
          Real.sqrt (periodicDiscreteConvectionInputPower H₁ (f 1))) := by
  obtain ⟨B, hB, hError⟩ := norm_sub_periodicDiscreteSmoothConvectionSelected_anchorNear_le m
  obtain ⟨D, hD, hNear⟩ := norm_periodicDiscreteSmoothConvectionSelected_near_le_localPower
  let C := max (6 * B) D
  have hC : 0 ≤ C := hD.trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro E hE₀ J hPad J₀ J₁ J₂ A H₀ H₁ hA hJ₀ hJ₁ hJ₂ hH₀ hH₁ u hu hper cell r
    L scale ε amp hL hScale hε hAmp hPhase hFull hFar hCollar₀ hCollar₁ f p full near
  have hr : f 2 = r := rfl
  have hInputs :
      (∑ i : Fin 3, ‖f 0 i‖) * (∑ j : Fin 3, ‖f 1 j‖) ≤ 3 * cellIntegral cell (gradientSquared u) := by
    let e := periodicDiscreteGradientSectionSignal E hE₀ u
    change (∑ i : Fin 3, ‖e i‖) * (∑ j : Fin 3, ‖e j‖) ≤ _
    rw [← sq]
    exact sq_sum_norm_periodicDiscreteGradientSectionSignal_le E hE₀ hu hper cell
  have hEnergy : 0 ≤ cellIntegral cell (gradientSquared u) := by
    have h := (gradientAmplitude_hasSum_sq hu hper cell).tsum_eq
    rw [← h]
    exact tsum_nonneg fun q => sq_nonneg ‖gradientAmplitude u q‖
  have hR : 0 ≤ amp / scale := div_nonneg hAmp hScale.le
  have hDecay : periodicDiscreteSmoothConvectionReceiverShellNorm J₂ (f 2) / (1 + L) ^ m ≤ ε * (amp / scale) := by
    rw [hr]
    calc
      _ ≤ (amp / scale) / (1 + L) ^ m := div_le_div_of_nonneg_right hFull (pow_nonneg (by linarith) _)
      _ ≤ (amp / scale) * ε := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hPhase hR
      _ = _ := mul_comm _ _
  constructor
  · have h := hError E J hPad J₀ J₁ J₂ A hA hJ₀ hJ₁ hJ₂ f hL (fun _ _ _ => 1)
      (fun _ _ _ => by rw [norm_one])
    have hReceiver : periodicDiscreteSmoothConvectionReceiverShellNorm J₂ (f 2) / (1 + L) ^ m +
        periodicDiscreteSmoothConvectionReceiverShellNorm (J₂ \ A) (f 2) ≤ 2 * (ε * (amp / scale)) := by
      rw [hr] at hDecay ⊢
      exact (add_le_add hDecay hFar).trans_eq (by ring)
    have hP : 0 ≤ (∑ i : Fin 3, ‖f 0 i‖) * (∑ j : Fin 3, ‖f 1 j‖) := by positivity
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hReceiver hB) hInputs hP
      (mul_nonneg hB (mul_nonneg (by norm_num) (mul_nonneg hε hR)))
    have hBC : 6 * B ≤ C := le_max_left (6 * B) D
    calc
      _ ≤ B * (2 * (ε * (amp / scale))) * (3 * cellIntegral cell (gradientSquared u)) := h.trans hm
      _ = (6 * B) * (ε * (amp / scale)) * cellIntegral cell (gradientSquared u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (mul_nonneg hε hR)) hEnergy
  · have h := hNear E J hPad J₀ J₁ A H₀ H₁ hJ₀ hJ₁ (fun z hz => hJ₂ z (hA hz)) hH₀ hH₁ f
      (fun _ _ _ => 1) L (fun _ _ _ => by rw [norm_one]) hCollar₀ hCollar₁
    have hRecv : periodicDiscreteSmoothConvectionReceiverShellNorm A (f 2) ≤ amp / scale :=
      (periodicDiscreteSmoothConvectionReceiverShellNorm_mono hA (f 2)).trans (hr.symm ▸ hFull)
    have hDRecv : D * periodicDiscreteSmoothConvectionReceiverShellNorm A (f 2) ≤ C * (amp / scale) :=
      (mul_le_mul_of_nonneg_left hRecv hD).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
    exact h.trans (mul_le_mul_of_nonneg_right hDRecv (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end NavierStokes
