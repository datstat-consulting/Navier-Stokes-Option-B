import PeriodicDiscreteWeightedConvectionCollar

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem periodicDiscreteConvectionInputCollar_eq_of_subset
    (L : ℝ) (z : GridPhase) (H J : Finset GridPhase) (hHJ : H ⊆ J)
    (hCollar : periodicDiscreteConvectionInputCollar L z J ⊆ H) :
    periodicDiscreteConvectionInputCollar L z J = periodicDiscreteConvectionInputCollar L z H := by
  ext x
  constructor
  · intro hx
    exact Finset.mem_filter.mpr ⟨hCollar hx, (Finset.mem_filter.mp hx).2⟩
  · intro hx
    exact Finset.mem_filter.mpr ⟨hHJ (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

/-- In a fixed output region the same near work uses any two restricted
    input lists that contain the respective unions of output-anchor collars. -/
theorem periodicDiscreteWeightedConvectionSelected_near_eq_restrict_inputs
    (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ) (J₀ J₁ J₂ H₀ H₁ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : GridPhase → GridPhase → GridPhase → ℂ) (L : ℝ)
    (hH₀ : H₀ ⊆ J₀) (hH₁ : H₁ ⊆ J₁)
    (h₀ : ∀ z ∈ J₂, periodicDiscreteConvectionInputCollar L z J₀ ⊆ H₀)
    (h₁ : ∀ z ∈ J₂, periodicDiscreteConvectionInputCollar L z J₁ ⊆ H₁) :
    periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f
      (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0) =
    periodicDiscreteWeightedConvectionSelected E p H₀ H₁ J₂ f
      (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0) := by
  rw [periodicDiscreteWeightedConvectionSelected_near_eq_sum_inputCollar E p J₀ J₁ J₂ f w L,
    periodicDiscreteWeightedConvectionSelected_near_eq_sum_inputCollar E p H₀ H₁ J₂ f w L]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun z hz => ?_
  rw [periodicDiscreteConvectionInputCollar_eq_of_subset L z H₀ J₀ hH₀ (h₀ z hz),
    periodicDiscreteConvectionInputCollar_eq_of_subset L z H₁ J₁ hH₁ (h₁ z hz)]

end NavierStokes
