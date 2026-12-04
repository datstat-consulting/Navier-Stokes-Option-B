import PeriodicRecurrentRegeneratedRetest

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

/-- Extend the preassigned source universe without changing its physical
    parameters or discarding any of the existing records. -/
noncomputable def addSourceEvents (ret : RegeneratedRetest regs basePoint) (extra : Register) :
    RegeneratedRetest regs basePoint := by
  classical
  exact { ret with sourceEvents := ret.sourceEvents ∪ extra }

variable (ret : RegeneratedRetest regs basePoint) (extra : Register)

theorem admittedHeatEvents_subset_addSourceEvents :
    ret.admittedHeatEvents ⊆ (ret.addSourceEvents extra).admittedHeatEvents := by
  classical
  intro x hx
  obtain ⟨hx, hfloor⟩ := Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨?_, hfloor⟩
  rcases Finset.mem_union.mp hx with hheat | hsource
  · exact Finset.mem_union_left _ hheat
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ hsource)

theorem analysisShells_subset_addSourceEvents :
    ret.analysisShells ⊆ (ret.addSourceEvents extra).analysisShells := by
  classical
  intro k hk
  rcases Finset.mem_union.mp hk with hk | hk
  · exact Finset.mem_union_left _ hk
  · obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_biUnion.mpr ⟨x, ret.admittedHeatEvents_subset_addSourceEvents extra hx, hjx⟩, hkj⟩)

theorem admitted_subset_addSourceEvents : ret.admitted ⊆ (ret.addSourceEvents extra).admitted := by
  classical
  intro j hj
  obtain ⟨hjlabels, hj⟩ := Finset.mem_filter.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨hjlabels, ?_⟩
  cases h : j.1 with
  | inl a => simp [h] at hj
  | inr a =>
    simp only [h, Sum.elim_inr] at hj ⊢
    exact ⟨hj.1, ret.analysisShells_subset_addSourceEvents extra hj.2⟩

theorem admittedEvents_subset_addSourceEvents :
    ret.admittedEvents ⊆ (ret.addSourceEvents extra).admittedEvents := by
  classical
  have hsub := ret.admitted_subset_addSourceEvents extra
  intro x hx
  change x ∈ admittedQueueRecords ret.records ret.admitted ∪
    (ret.admitted.powerset.filter (fun P => ret.frontier ≤ hu.ownershipInputClusterPower P r)).image (fun P => (P, r)) at hx
  change x ∈ admittedQueueRecords ret.records (ret.addSourceEvents extra).admitted ∪
    ((ret.addSourceEvents extra).admitted.powerset.filter (fun P => ret.frontier ≤ hu.ownershipInputClusterPower P r)).image (fun P => (P, r))
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨hxrec, hxsub⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxrec, hxsub.trans hsub⟩)
  · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hPsub, hpower⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hPsub).trans hsub), hpower⟩, rfl⟩)

theorem events_subset_addSourceEvents : ret.events ⊆ (ret.addSourceEvents extra).events := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ret.admittedEvents_subset_addSourceEvents extra hx))
  · exact Finset.mem_union_right _ (ret.admittedHeatEvents_subset_addSourceEvents extra hx)

/-- Every new record is admitted with all of its incident frequency bands,
    unless one of its inputs lies below the fixed recurrent floor. -/
theorem addSourceEvents_admitted_or_below {x : FloorTaylorEvent} (hx : x ∈ extra) :
    x ∈ (ret.addSourceEvents extra).admittedHeatEvents ∨
      ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale := by
  classical
  by_cases hf : ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n
  · left
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_right _ hx), hf⟩
  · right
    push Not at hf
    exact hf

theorem addSourceEvents_band_has_trace {x : FloorTaylorEvent} (hx : x ∈ extra)
    (hfloor : ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n)
    {active : Register} (hactive : x ∈ active) {j : OwnershipInputPacketIndex} (hj : j ∈ x.1)
    {n : WaveVector} (hn : n ∈ ownershipInputPacketModes j) (hn₀ : n ≠ 0)
    {k : ℤ} (hk : n ∈ periodicDyadicBandModes k) :
    k ∈ (ret.addSourceEvents extra).shells ∧ Sum.inr x ∈ (ret.addSourceEvents extra).hull active k := by
  have hx' : x ∈ (ret.addSourceEvents extra).admittedHeatEvents := by
    rcases ret.addSourceEvents_admitted_or_below extra hx with h | ⟨n, hn, hlt⟩
    · exact h
    · exact (hlt.not_ge (hfloor n hn)).elim
  exact (ret.addSourceEvents extra).heatEvent_band_has_trace hx' hactive hj hn hn₀ hk

/-- Expanding the registry can add only old analysis shells or shells
    below the uniform frequency ceiling of the added records. -/
theorem analysisShell_addSourceEvents_old_or_le {Q : ℝ}
    (hbound : ∀ x ∈ extra, ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ Q)
    {k : ℕ} (hk : k ∈ (ret.addSourceEvents extra).analysisShells) :
    k ∈ ret.analysisShells ∨ periodicDyadicScale (k : ℤ) ≤ Q := by
  classical
  rcases Finset.mem_union.mp hk with hk | hk
  · exact Or.inl (Finset.mem_union_left _ hk)
  obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
  have hxparts := Finset.mem_filter.mp hx
  have hxoldOrNew : x ∈ ret.admittedHeatEvents ∨ x ∈ extra := by
    rcases Finset.mem_union.mp hxparts.1 with hheat | hsource
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hheat, hxparts.2⟩)
    · rcases Finset.mem_union.mp hsource with hsource | hextra
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hsource, hxparts.2⟩)
      · exact Or.inr hextra
  rcases hxoldOrNew with hxold | hxnew
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_biUnion.mpr ⟨x, hxold, hjx⟩, hk⟩))
  · right
    by_cases hne : (ownershipInputPacketModes j).Nonempty
    · obtain ⟨n, hn⟩ := hne
      have hsupp : (ownershipInputPacketModes j).Nonempty := ⟨n, hn⟩
      have hnQ := hbound x hxnew n (Finset.mem_biUnion.mpr ⟨j, hjx, hn⟩)
      cases hlabel : j.1 with
      | inl d => simp [hsupp, hlabel] at hk
      | inr d =>
        have hk' : k = d.1.toNat := by simpa only [if_pos hsupp, hlabel, Sum.elim_inr, Finset.mem_singleton] using hk
        have hn' : n ∈ periodicDyadicBandModes d.1 := by
          simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inr] using hn
        have hd : 0 < d.1 := lt_of_not_ge fun h => by
          rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hn'
          exact Finset.notMem_empty _ hn'
        rw [hk', Int.toNat_of_nonneg hd.le]
        exact (mem_periodicDyadicBandModes.mp hn').1.le.trans hnQ
    · simp [if_neg hne] at hk

/-- The extra neighboring slices lie below twice the added input ceiling;
    all other slices were already in the original hull. -/
theorem shell_addSourceEvents_old_or_le {Q : ℝ}
    (hbound : ∀ x ∈ extra, ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ Q)
    {k : ℤ} (hk : k ∈ (ret.addSourceEvents extra).shells) :
    k ∈ ret.shells ∨ periodicDyadicScale k ≤ 2 * Q := by
  classical
  rcases Finset.mem_union.mp hk with hk | hk
  · exact Or.inl (Finset.mem_union_left _ hk)
  obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
  have h₁ : (j : ℤ) ≤ k + 1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hkj; omega
  have h₂ : k ≤ (j : ℤ) + 1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hkj; omega
  rcases ret.analysisShell_addSourceEvents_old_or_le extra hbound hj with hold | hnew
  · exact Or.inl (ret.adjacent_mem_shells hold h₁ h₂)
  · right
    have hstep : periodicDyadicScale ((j : ℤ) + 1) = 2 * periodicDyadicScale (j : ℤ) := by
      simp [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    exact (periodicDyadicScale_mono h₂).trans (hstep.le.trans (mul_le_mul_of_nonneg_left hnew (by norm_num)))

/-- A preselected cutoff covers every shell after adding bounded records. -/
theorem shell_addSourceEvents_le_cutoff {Q : ℝ} {N : ℕ}
    (hbound : ∀ x ∈ extra, ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ Q)
    (hN : ret.taylorCutoff ≤ N) (hQ : 2 * Q ≤ periodicDyadicScale (N : ℤ))
    {k : ℤ} (hk : k ∈ (ret.addSourceEvents extra).shells) :
    periodicDyadicScale k ≤ periodicDyadicScale (N : ℤ) := by
  rcases ret.shell_addSourceEvents_old_or_le extra hbound hk with hold | hnew
  · have hkn : k ≤ (k.toNat : ℤ) := by
      by_cases hnonneg : 0 ≤ k
      · rw [Int.toNat_of_nonneg hnonneg]
      · exact (le_of_not_ge hnonneg).trans (Int.natCast_nonneg _)
    have hnat : k.toNat ≤ N := ((Finset.le_sup (f := Int.toNat) hold).trans (le_max_right _ _)).trans hN
    have hkN : k ≤ (N : ℤ) := hkn.trans (by exact_mod_cast hnat)
    exact periodicDyadicScale_mono hkN
  · exact hnew.trans hQ

/-- The energy-selected section contains the actual retained input cutoff
    whenever its dyadic ceiling dominates the old and added shell scales. -/
theorem band_subset_addSourceEvents_retainedInput {Q : ℝ} {N : ℕ}
    (hbound : ∀ x ∈ extra, ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ Q)
    (hN : ret.taylorCutoff ≤ N) (hQ : 2 * Q ≤ periodicDyadicScale (N : ℤ))
    {k : ℤ} (hk : k ∈ (ret.addSourceEvents extra).shells) :
    periodicDyadicBandModes k ⊆ retainedRegistryInputModes N ((ret.addSourceEvents extra).receiverSignedSection N) := by
  intro n hn
  have hscale := ret.shell_addSourceEvents_le_cutoff extra hbound hN hQ hk
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · exact Finset.mem_union_left _ ((ret.addSourceEvents extra).band_subset_sectionModes k hk hn)
  · exact (mem_periodicDyadicBandModes.mp hn).2.le.trans (mul_le_mul_of_nonneg_left hscale (by norm_num))

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
