import PeriodicDiscreteGradientReconstruction

open Set
open scoped InnerProductSpace ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- Padding by the complete analysis band leaves the physical gradient
    coefficient of each retained sampled label exactly equal to its
    registry coefficient. -/
theorem SolvesOn.periodicGradientSectionCoefficient_eq_physicalInputPacketCoefficient
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (z : GridPhase) (hE : periodicDyadicBandModes z.1 ⊆ E) (i : Fin 3) :
    let c n := (frequencyMagnitude n : ℂ) • velocityFourierCoeff (fun x => u (x, t)) n
    periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal E hE₀ c i) z =
      hu.physicalInputPacketCoefficient t (Sum.inr z, i) := by
  classical
  intro c
  have hsol (n : WaveVector) : waveDot n (c n) = 0 := by
    dsimp only [c]
    rw [waveDot_smul, velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ht) n, mul_zero]
  let A : PeriodicSignalL2 := periodicDyadicDiscreteGaussianAtom z
  rw [periodicDyadicDiscreteGaussianIsometry_apply,
    hu.physicalInputPacketCoefficient_eq_sum ht (Sum.inr z, i) E hE]
  change ⟪A, periodicModeSynthesis E (fun n => lerayMode n (c n) i)⟫_ℂ = _
  unfold periodicModeSynthesis
  rw [inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [inner_smul_right]
  rw [lerayMode_of_solenoidal (hsol n), ← inner_conj_symm A (UnitAddTorus.mFourierBasis n),
    ← mFourierCoeff_eq_inner_basis]
  rw [Finset.sum_eq_single i]
  · simp only [ownershipInputPacketFourier_gaussian, if_true, map_mul, Complex.conj_ofReal]
    change ((frequencyMagnitude n : ℂ) * velocityFourierCoeff (fun x => u (x, t)) n i) *
      conj (UnitAddTorus.mFourierCoeff A n) = _
    dsimp only [A]
    ring
  · intro j _ hji
    simp [ownershipInputPacketFourier_gaussian, Ne.symm hji]
  · simp

private def periodicGridInputLabel : GridPhase × Fin 3 ↪ OwnershipInputPacketIndex where
  toFun z := (Sum.inr z.1, z.2)
  inj' := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    obtain ⟨hxy, hij⟩ := Prod.mk.inj h
    exact Prod.ext (Sum.inr.inj hxy) hij

/-- The polarized Gaussian input labels in one selected spatial cluster. -/
def periodicConvectionGridOwnershipInputs (J : Finset GridPhase) : Finset OwnershipInputPacketIndex :=
  (J ×ˢ (Finset.univ : Finset (Fin 3))).map periodicGridInputLabel

theorem periodicConvectionGridOwnershipInputs_mono {J K : Finset GridPhase} (h : J ⊆ K) :
    periodicConvectionGridOwnershipInputs J ⊆ periodicConvectionGridOwnershipInputs K := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
  exact Finset.mem_map.mpr ⟨x, Finset.mem_product.mpr ⟨h (Finset.mem_product.mp hx).1, Finset.mem_univ _⟩, rfl⟩

theorem periodicConvectionGridOwnershipInputs_modes {J : Finset GridPhase} {n : WaveVector}
    (hn : n ∈ ownershipInputClusterModes (periodicConvectionGridOwnershipInputs J)) :
    ∃ z ∈ J, n ∈ periodicDyadicBandModes z.1 := by
  obtain ⟨z, hz, hn⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨⟨x, i⟩, hx, rfl⟩ := Finset.mem_map.mp hz
  exact ⟨x, (Finset.mem_product.mp hx).1, hn⟩

/-- The actual sampled gradient square sum equals the power of the same
    polarized input cluster in the stopping registry. -/
theorem SolvesOn.periodicGradientSection_power_eq_ownershipInputClusterPower
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (J : Finset GridPhase) (hE : ∀ z ∈ J, periodicDyadicBandModes z.1 ⊆ E) :
    let c n := (frequencyMagnitude n : ℂ) • velocityFourierCoeff (fun x => u (x, t)) n
    (∑ i : Fin 3, ∑ z ∈ J,
      ‖periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal E hE₀ c i) z‖ ^ 2) =
        hu.ownershipInputClusterPower (periodicConvectionGridOwnershipInputs J) t := by
  intro c
  rw [SolvesOn.ownershipInputClusterPower, periodicConvectionGridOwnershipInputs, Finset.sum_map,
    Finset.sum_product, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun i _ => by
    rw [hu.periodicGradientSectionCoefficient_eq_physicalInputPacketCoefficient ht E hE₀ z (hE z hz) i]
    rfl

end NavierStokes
