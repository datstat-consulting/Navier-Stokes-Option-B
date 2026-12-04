import PeriodicAffineCrossingOwnership

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 2500000 in
/-- A charged affine ownership bundle produces a band-limited input
    cluster and either reset activity or an earlier velocity first hit. -/
theorem SolvesOn.affineOwnershipBundle_earlier_velocity_parent
    {T ν a q d bound M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ha : 0 ≤ a) (haq : a < q) (hq : q < T)
    (hd : 0 < d) (hbound : 0 < bound) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (K : Finset OwnershipInteractionPacketIndex)
    (hK : ∀ z ∈ K, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ S).Nonempty)
    (hcharge : d ^ 2 / 2 ≤ bound ^ 2 *
      ∑ z ∈ K, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) :
    ∃ R ≥ (1 : ℝ), ∃ level > (0 : ℝ), ∃ P : Finset OwnershipInputPacketIndex,
      (∀ z ∈ K, z.2.1 ∈ P ∧ z.2.2 ∈ P) ∧
      (∀ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ≤ 4 * R) ∧
      (∃ t ∈ Ioo a q, level ≤ hu.ownershipInputClusterPower P t) ∧
      (level ≤ hu.ownershipInputClusterPower P a ∨
        ∃ t ∈ Ioo a q, hu.ownershipInputClusterPower P t = level ∧
          (∀ v ∈ Ico a t, hu.ownershipInputClusterPower P v < level) ∧
          ∃ test : WaveVector → ComplexVelocity,
            (∀ k ∉ ownershipInputClusterModes P, test k = 0) ∧
            (∀ k, waveDot k (test k) = 0) ∧
            (∑ k ∈ ownershipInputClusterModes P, ∑ i : Fin 3, ‖test k i‖ ^ 2) = 1 ∧
            Real.sqrt level / (4 * R) ≤
              (periodicBandPairing (ownershipInputClusterModes P) test (velocityFourierCoeff (fun x => u (x, t)))).re ∧
            ∀ v ∈ Ico a t,
              ‖periodicBandPairing (ownershipInputClusterModes P) test (velocityFourierCoeff (fun x => u (x, v)))‖ <
                (periodicBandPairing (ownershipInputClusterModes P) test (velocityFourierCoeff (fun x => u (x, t)))).re) := by
  classical
  let R := max 1 (max M (∑ k ∈ S, frequencyMagnitude k))
  have hR : 1 ≤ R := le_max_left _ _
  have hM : M ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hsumR : (∑ k ∈ S, frequencyMagnitude k) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hSR : S ⊆ annularCutoffModes R := by
    intro n hn
    apply mem_annularCutoffModes.mpr
    refine ⟨fun hz => hS (hz ▸ hn), ?_⟩
    exact (Finset.single_le_sum (fun k _ => frequencyMagnitude_nonneg k) hn).trans hsumR
  have hMR : annularCutoffModes M ⊆ annularCutoffModes R := by
    intro n hn
    obtain ⟨hn0, hnM⟩ := mem_annularCutoffModes.mp hn
    exact mem_annularCutoffModes.mpr ⟨hn0, hnM.trans hM⟩
  let P := (K.image fun z => z.2.1) ∪ (K.image fun z => z.2.2)
  have hP (z : OwnershipInteractionPacketIndex) (hz : z ∈ K) : z.2.1 ∈ P ∧ z.2.2 ∈ P :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩
  have hoverlap (z : OwnershipInputPacketIndex) (hz : z ∈ P) :
      (ownershipInputPacketModes z ∩ annularCutoffModes R).Nonempty := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨n, hn⟩ := (hK w hw).1
      exact ⟨n, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hn).1, hMR (Finset.mem_inter.mp hn).2⟩⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨n, hn⟩ := (hK w hw).2
      exact ⟨n, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hn).1, hSR (Finset.mem_inter.mp hn).2⟩⟩
  have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) : frequencyMagnitude n ≤ 4 * R := by
    obtain ⟨z, hz, hn⟩ := Finset.mem_biUnion.mp hn
    exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hoverlap z hz) hn
  obtain ⟨E₀, hE₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hq).mono (Icc_subset_Icc_left ha))
  let E := max 1 E₀
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (t : ℝ) (ht : t ∈ Icc a q) : cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E := by
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨ha.trans ht.1, ht.2.trans_lt hq⟩
    have hnorm := hE₀ t ht
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at hnorm
    exact hnorm.trans (le_max_right _ _)
  let charge := d / (2 * bound)
  have hchargePos : 0 < charge := by dsimp only [charge]; positivity
  let L := charge / (4 * Real.sqrt (q - a))
  have hL : 0 < L := by dsimp only [L]; positivity [sub_pos.mpr haq]
  let mass := ∑ z ∈ K, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2
  have hmass₀ : 0 ≤ mass := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass : charge ^ 2 ≤ mass := by
    dsimp only [charge]
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos (by norm_num) hbound))).mpr
    change d ^ 2 / 2 ≤ bound ^ 2 * mass at hcharge
    nlinarith [mul_nonneg (sq_nonneg bound) hmass₀]
  have hsum : charge ^ 2 ≤ ∑ z ∈ K, ‖∫ t in Ioc a q,
      ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := hmass
  obtain ⟨t, ht, hlevel⟩ := hu.exists_earlier_ownership_input_cluster ha haq hq hchargePos hE K P hP hcap hsum
  have hgap : 0 < charge ^ 2 / (4 * E ^ 2) := by positivity
  have htq : t < q := ht.2.trans_lt (sub_lt_self q hgap)
  refine ⟨R, hR, L, hL, P, hP, hband, ⟨t, ⟨ht.1, htq⟩, hlevel⟩, ?_⟩
  by_cases hreset : hu.ownershipInputClusterPower P a < L
  · right
    obtain ⟨v, hv, hvLevel, hvFirst⟩ := hu.exists_earlier_ownership_input_first_crossing
      ha haq hq hchargePos hE K P hP hcap hreset hsum
    have hvq : v < q := hv.2.trans_lt (sub_lt_self q hgap)
    have hvT : v < T := hvq.trans hq
    obtain ⟨test, hsupp, hsol, hnorm, hpair, hearly⟩ :=
      hu.exists_velocity_test_at_input_cluster_first_crossing ha hv.1.le hvT hL (by positivity) P hband hvLevel hvFirst
    exact ⟨v, ⟨hv.1, hvq⟩, hvLevel, hvFirst, test, hsupp, hsol, hnorm, hpair, hearly⟩
  · exact Or.inl (le_of_not_gt hreset)

end NavierStokes
