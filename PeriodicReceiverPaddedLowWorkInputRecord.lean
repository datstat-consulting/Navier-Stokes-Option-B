import PeriodicRecurrentRegeneratedRetest

open Set

namespace NavierStokes

set_option maxHeartbeats 2100000 in
/-- The charged low-input test on the padded section already determines
    an earlier normalized velocity test in a finite registry fixed before
    the receiver mask. Its cluster is tested at its own frontier. -/
theorem SolvesOn.exists_paddedLowWork_velocityInputRegistry
    {T ν r s scale terminal : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hscale : 0 < scale) (hterminal : 0 < terminal) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ pairs : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels pairs
      ∃ records : Finset FloorTaylorEvent, records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ {K : Finset ℤ} {E : Finset WaveVector} {L q : ℝ} (G : PeriodicRetainedTransitionTest K N E L),
          q ∈ Ioc r s → terminal / 256 ≤ scale * G.runningWork u r q →
          ∃ P ⊆ U, P.Nonempty ∧
            (∀ j ∈ P, (ownershipInputPacketModes j ∩ retainedRegistryInputModes N E).Nonempty) ∧
            ∃ a ∈ Ico r q,
              ((a = r ∧ frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, a) ∈ records) ∧
                HeatInputVelocityParent u r a (4 * periodicDyadicScale (N : ℤ)) frontier P := by
  let d := terminal / 256 / scale
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨frontier, hf, pairs, records, hcard, hrecords, hfind⟩ :=
    hu.exists_lowMixedRegistry_input_crossing_registry hν hr hrs hs hd N
  refine ⟨frontier, hf, pairs, records, hcard, hrecords, ?_⟩
  intro K E L q G hq hcharge
  have hwork : d ≤ |G.runningWork u r q| :=
    ((div_le_iff₀ hscale).mpr (by simpa only [mul_comm] using hcharge)).trans (le_abs_self _)
  obtain ⟨P, hP, hcontact, hwhen⟩ := hfind K G.shells G.shellsBelow E G.zeroNotMem G.sectionCovered
    G.shellsCovered G.mask G.maskMeasurable G.maskBound G.maskSupported G.second G.selector G.selectorMeasurable
    G.selectorBound hq le_rfl hwork
  obtain ⟨a, ha, hreg⟩ : ∃ a ∈ Ico r q,
      (a = r ∧ frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, a) ∈ records := by
    rcases hwhen with hreset | ⟨a, ha, hrecord⟩
    · exact ⟨r, ⟨le_rfl, hq.1⟩, Or.inl ⟨rfl, hreset⟩⟩
    · exact ⟨a, ⟨ha.1.le, ha.2⟩, Or.inr hrecord⟩
  have hpower : frontier ≤ hu.ownershipInputClusterPower P a := by
    rcases hreg with ⟨rfl, hp⟩ | hrecord
    · exact hp
    · exact (hrecords _ hrecord).2.2.1.ge
  have hne : P.Nonempty := by
    by_contra! he
    rw [he, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hpower
    exact hf.not_ge hpower
  refine ⟨P, hP, hne, hcontact, a, ha, hreg, ?_⟩
  let cutoff := 4 * periodicDyadicScale (N : ℤ)
  have hband (k : WaveVector) (hk : k ∈ ownershipInputClusterModes P) :
      frequencyMagnitude k ≤ 4 * cutoff := by
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    refine ownershipInputPacket_frequency_le_of_cutoff_overlap ?_ hkj
    obtain ⟨n, hn⟩ := hcontact j hj
    obtain ⟨hnj, hnE⟩ := Finset.mem_inter.mp hn
    exact ⟨n, Finset.mem_inter.mpr ⟨hnj, retainedRegistryInputModes_subset_cutoff N E G.zeroNotMem hnE⟩⟩
  have hprior (v : ℝ) (hv : v ∈ Ico r a) : hu.ownershipInputClusterPower P v < hu.ownershipInputClusterPower P a := by
    rcases hreg with ⟨heq, _⟩ | hrecord
    · exact ((heq ▸ hv.2).not_ge hv.1).elim
    · obtain ⟨_, _, hp, hfirst⟩ := hrecords _ hrecord
      exact (hfirst v hv).trans_eq hp.symm
  have haT := ha.2.trans ((hq.2.trans_lt hs))
  have hcut : 0 < 4 * cutoff :=
    mul_pos (by norm_num) (mul_pos (by norm_num) (periodicDyadicScale_pos _))
  obtain ⟨v, hv, hsol, hunit, hhit, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
    hr ha.1 haT (hf.trans_le hpower) hcut P hband rfl hprior
  exact ⟨hband, hpower.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans ha.1, haT⟩ P),
    v, hv, hsol, hunit, (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hpower) hcut.le).trans hhit, hfirst⟩

#print axioms SolvesOn.exists_paddedLowWork_velocityInputRegistry

end NavierStokes
