import PeriodicDiscreteConvectionRegistryPower
import PeriodicAffineClusterVelocityNormCap
import PeriodicConvectionPhysicalPacketKernel

open scoped ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- Every complete analysis band of a selected sampled label is contained
    in the mode set of its polarized input cluster. -/
theorem periodicDyadicBandModes_subset_gridOwnershipClusterModes
    {H : Finset GridPhase} {z : GridPhase} (hz : z ∈ H) :
    periodicDyadicBandModes z.1 ⊆ ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H) := by
  intro n hn
  apply Finset.mem_biUnion.mpr
  refine ⟨(Sum.inr z, 0), ?_, hn⟩
  unfold periodicConvectionGridOwnershipInputs
  exact Finset.mem_map.mpr ⟨(z, 0), Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, rfl⟩

private theorem ownershipInputPacketFourier_grid_vector (z : GridPhase) (j : Fin 3) (n : WaveVector) :
    (fun i => ownershipInputPacketFourier (Sum.inr z, j) (n, i)) =
      UnitAddTorus.mFourierCoeff (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2) n •
        (show ComplexVelocity from Pi.single j (1 : ℂ)) := by
  funext i
  rw [ownershipInputPacketFourier_gaussian, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- The canonical terminal velocity test of the selected polarized input
    cluster uses the actual sampled solenoidal Gaussian atoms with the
    gradient weight on the Fourier synthesis. -/
theorem ownershipClusterVelocityTest_grid_eq_sum
    (H : Finset GridPhase) (a : OwnershipInputPacketIndex → ℂ) (n : WaveVector) :
    ownershipClusterVelocityTest (periodicConvectionGridOwnershipInputs H) a n =
      ∑ z ∈ H, ∑ j : Fin 3, a (Sum.inr z, j) • ((frequencyMagnitude n : ℂ) •
        periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) := by
  classical
  have hS : ownershipInputPacketSynthesis (periodicConvectionGridOwnershipInputs H) a n =
      ∑ z ∈ H, ∑ j : Fin 3, a (Sum.inr z, j) •
        (fun i => ownershipInputPacketFourier (Sum.inr z, j) (n, i)) := by
    funext i
    simp only [ownershipInputPacketSynthesis, periodicConvectionGridOwnershipInputs,
      Finset.sum_map, Finset.sum_product, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  unfold ownershipClusterVelocityTest
  change (periodicLerayModeLinear n) ((frequencyMagnitude n : ℂ) • _) = _
  rw [hS, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_comm (frequencyMagnitude n : ℂ) (a (Sum.inr z, j)),
    ownershipInputPacketFourier_grid_vector, map_smul]
  rfl

/-- The canonical detector's finite Fourier sum decomposes into the same
    physical Gaussian velocities that appear in the collar construction. -/
theorem periodicComplexVelocityModeSum_ownershipClusterVelocityTest_grid_eq_sum
    (H : Finset GridPhase) (a : OwnershipInputPacketIndex → ℂ) (x : PacketTorus) (i : Fin 3) :
    let D := ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H)
    periodicComplexVelocityModeSum D
      (ownershipClusterVelocityTest (periodicConvectionGridOwnershipInputs H) a) x i =
      ∑ z ∈ H, ∑ j : Fin 3, a (Sum.inr z, j) * periodicComplexVelocityModeSum D
        (fun n => (frequencyMagnitude n : ℂ) •
          periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x i := by
  intro D
  unfold periodicComplexVelocityModeSum
  simp only [ownershipClusterVelocityTest_grid_eq_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_comm

#print axioms ownershipClusterVelocityTest_grid_eq_sum
#print axioms periodicComplexVelocityModeSum_ownershipClusterVelocityTest_grid_eq_sum

end NavierStokes
