import PeriodicScaleReducedRegistry
import AnnularRecurrentOwnership

namespace NavierStokes

/-- Every mode in a registered input cluster lies within four times the
    retained cutoff when each constituent packet meets that cutoff. -/
theorem ownershipInputCluster_frequency_le_of_retained_overlap
    (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (P : Finset OwnershipInputPacketIndex)
    (hP : ∀ z ∈ P, (ownershipInputPacketModes z ∩ retainedRegistryInputModes N E).Nonempty)
    {n : WaveVector} (hn : n ∈ ownershipInputClusterModes P) :
    frequencyMagnitude n ≤ 16 * periodicDyadicScale (N : ℤ) := by
  classical
  obtain ⟨z, hz, hnz⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨m, hm⟩ := hP z hz
  obtain ⟨hmz, hmE⟩ := Finset.mem_inter.mp hm
  have hcontact : (ownershipInputPacketModes z ∩
      annularCutoffModes (4 * periodicDyadicScale (N : ℤ))).Nonempty :=
    ⟨m, Finset.mem_inter.mpr ⟨hmz, retainedRegistryInputModes_subset_cutoff N E hE₀ hmE⟩⟩
  have h := ownershipInputPacket_frequency_le_of_cutoff_overlap hcontact hnz
  linarith only [h]

/-- The parent cluster produced by scale reduction has no Fourier modes
    above the explicit `scale^(3/2)` cutoff. -/
theorem ownershipInputCluster_frequency_le_of_scaleReduced_registry
    {scale B : ℝ} (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (P : Finset OwnershipInputPacketIndex)
    (hP : ∀ z ∈ P, (ownershipInputPacketModes z ∩ retainedRegistryInputModes N E).Nonempty)
    (hcut : 4 * periodicDyadicScale (N : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale))
    {n : WaveVector} (hn : n ∈ ownershipInputClusterModes P) :
    frequencyMagnitude n ≤ 256 * max 1 B * (scale * Real.sqrt scale) := by
  have h := ownershipInputCluster_frequency_le_of_retained_overlap N E hE₀ P hP hn
  linarith only [h, hcut]

end NavierStokes
