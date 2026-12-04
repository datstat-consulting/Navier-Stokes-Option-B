import PeriodicAffineCutoffReceiverRootAnchor
import PeriodicDiscreteWeightedConvectionTail

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- Grouping the exact output coefficient mass by shell gives the squared
    receiver norms used by the weighted convection charge. -/
theorem sum_sq_periodicDiscreteConvectionShellCoefficientNorm_eq_receiverMass
    (A : Finset GridPhase) (f : Fin 3 → PeriodicMeanZeroL2) :
    (∑ i : Fin 3, ∑ k ∈ A.image Sigma.fst, periodicDiscreteConvectionShellCoefficientNorm A k (f i) ^ 2) =
      ∑ i : Fin 3, ∑ z ∈ A, ‖periodicDyadicDiscreteGaussianIsometry (f i) z‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_periodicDiscreteConvection_by_shell A (fun z => ‖periodicDyadicDiscreteGaussianIsometry (f i) z‖ ^ 2)]
  exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A particular receiver factor in the weighted convection charge is
    bounded by the square root of the same finite output coefficient mass. -/
theorem periodicDiscreteConvectionShellCoefficientNorm_le_sqrt_receiverMass
    (A : Finset GridPhase) (f : Fin 3 → PeriodicMeanZeroL2) (i : Fin 3) {k : ℤ}
    (hk : k ∈ A.image Sigma.fst) :
    periodicDiscreteConvectionShellCoefficientNorm A k (f i) ≤
      Real.sqrt (∑ j : Fin 3, ∑ z ∈ A, ‖periodicDyadicDiscreteGaussianIsometry (f j) z‖ ^ 2) := by
  rw [← sum_sq_periodicDiscreteConvectionShellCoefficientNorm_eq_receiverMass]
  apply Real.le_sqrt_of_sq_le
  exact (Finset.single_le_sum (fun l _ => sq_nonneg (periodicDiscreteConvectionShellCoefficientNorm A l (f i))) hk).trans
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun l _ =>
      sq_nonneg (periodicDiscreteConvectionShellCoefficientNorm A l (f j))) (Finset.mem_univ i))

end NavierStokes
