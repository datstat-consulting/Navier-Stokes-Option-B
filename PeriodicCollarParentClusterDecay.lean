import PeriodicCollarParentShellDecay

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- A fixed relative scale window contains a bounded number of dyadic
    shells, uniformly over the parent chart scale. -/
theorem exists_card_bound_periodicDyadicScales_in_relative_window
    {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ N : ℕ, ∀ {scale : ℝ}, 0 < scale → ∀ S : Finset ℤ,
      (∀ k ∈ S, lo * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ hi * scale) →
      S.card ≤ N := by
  classical
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (hi / lo) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, ?_⟩
  intro scale hscale S hS
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    have ha : a ∈ S := Finset.min'_mem _ _
    have hSub : S ⊆ Finset.Icc a (a + (n : ℤ)) := by
      intro k hk
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk, ?_⟩
      by_contra! h
      have H : periodicDyadicScale (a + (n : ℤ)) ≤ periodicDyadicScale k :=
        periodicDyadicScale_mono h.le
      rw [show periodicDyadicScale (a + (n : ℤ)) = periodicDyadicScale a * (2 : ℝ) ^ n by
        simp only [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]] at H
      have hn' : hi < lo * (2 : ℝ) ^ n := by
        simpa only [mul_comm] using (div_lt_iff₀ hlo).mp hn
      have hContr : hi * scale < periodicDyadicScale k := calc
        _ < (lo * (2 : ℝ) ^ n) * scale := mul_lt_mul_of_pos_right hn' hscale
        _ = (lo * scale) * (2 : ℝ) ^ n := by ring
        _ ≤ periodicDyadicScale a * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right (hS a ha).1 (by positivity)
        _ ≤ _ := H
      exact (hS k hk).2.not_gt hContr
    refine (Finset.card_le_card hSub).trans_eq ?_
    rw [Int.card_Icc]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The actual velocity synthesis of a polarized collar cluster has a
    uniform spatial tail when the sampled shells lie in a fixed relative
    window. The estimate uses the cluster's original coefficient power. -/
theorem norm_periodicComplexVelocityModeSum_collaredOwnershipCluster_le
    (m : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * scale) →
      ∀ (a : OwnershipInputPacketIndex → ℂ) (center x : PacketTorus) (L : ℝ), 0 ≤ L →
      (∀ z ∈ H, scale * ‖periodicPacketGridPoint z.2.1 - center‖ ≤ L) →
      ∀ i : Fin 3,
      let D := ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H)
      ‖periodicComplexVelocityModeSum D
        (ownershipClusterVelocityTest (periodicConvectionGridOwnershipInputs H) a) x i‖ ≤
        C * ((hi * scale) * ((hi * scale) * Real.sqrt (hi * scale))) *
          Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2) /
            (1 + lo * max 0 (scale * ‖center - x‖ - L)) ^ m := by
  classical
  obtain ⟨B, hB, hShell⟩ := norm_periodicCollarParent_shellSum_le_of_spatial_separation m
  obtain ⟨N, hN⟩ := exists_card_bound_periodicDyadicScales_in_relative_window (hi := hi) hlo
  refine ⟨B * Real.sqrt N, by positivity, ?_⟩
  intro scale hscale H hBand a center x L hL hCenter i D
  let S := H.image Sigma.fst
  let P (k : ℤ) := periodicDiscreteConvectionShellLabels H k
  let E (k : ℤ) := ∑ z ∈ P k, ∑ j : Fin 3, ‖a (Sum.inr (⟨k, z⟩ : GridPhase), j)‖ ^ 2
  let d := lo * max 0 (scale * ‖center - x‖ - L)
  let amp := (hi * scale) * ((hi * scale) * Real.sqrt (hi * scale))
  let K := B * amp / (1 + d) ^ m
  let mode (z : GridPhase) (j : Fin 3) := periodicComplexVelocityModeSum D
    (fun n => (frequencyMagnitude n : ℂ) • periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x i
  have hd : 0 ≤ d := mul_nonneg hlo.le (le_max_left _ _)
  have hK : 0 ≤ K := by dsimp only [K, amp]; positivity
  have hPow : (∑ k ∈ S, E k) = ∑ z ∈ H, ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2 :=
    (sum_periodicDiscreteConvection_by_shell H (fun z => ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2)).symm
  have hCount : S.card ≤ N := hN hscale S (fun _ hk => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    exact (hBand z hz).2)
  have hE₀ (k : ℤ) : 0 ≤ E k := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEach (k : ℤ) (hk : k ∈ S) :
      ‖∑ z ∈ P k, ∑ j : Fin 3, a (Sum.inr (⟨k, z⟩ : GridPhase), j) * mode ⟨k, z⟩ j‖ ≤ K * Real.sqrt (E k) := by
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hk
    have h := hBand z₀ hz₀
    have hSep (z : PeriodicConvectionGridPacket z₀.1) (hz : z ∈ P z₀.1) :
        d ≤ periodicDyadicScale z₀.1 * ‖periodicPacketGridPoint z.1 - x‖ := by
      have hc := hCenter _ ((mem_periodicDiscreteConvectionShellLabels H z₀.1 z).mp hz)
      change scale * ‖periodicPacketGridPoint z.1 - center‖ ≤ L at hc
      have hDist : ‖center - x‖ ≤ ‖center - periodicPacketGridPoint z.1‖ + ‖periodicPacketGridPoint z.1 - x‖ := by
        simpa only [dist_eq_norm] using dist_triangle center (periodicPacketGridPoint z.1) x
      rw [norm_sub_rev center (periodicPacketGridPoint z.1)] at hDist
      have hh := mul_le_mul_of_nonneg_left hDist hscale.le
      rw [mul_add] at hh
      have hq : max 0 (scale * ‖center - x‖ - L) ≤ scale * ‖periodicPacketGridPoint z.1 - x‖ :=
        max_le (by positivity) (by linarith only [hh, hc])
      calc
        _ ≤ lo * (scale * ‖periodicPacketGridPoint z.1 - x‖) := mul_le_mul_of_nonneg_left hq hlo.le
        _ = (lo * scale) * ‖periodicPacketGridPoint z.1 - x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg _)
    have hAtom := hShell h.1 D (P z₀.1) (periodicDyadicBandModes_subset_gridOwnershipClusterModes hz₀)
      (fun z j => a (Sum.inr z, j)) x i d hd hSep
    refine hAtom.trans ?_
    have hW : periodicDyadicScale z₀.1 * (periodicDyadicScale z₀.1 * Real.sqrt (periodicDyadicScale z₀.1)) ≤ amp := by
      have hle := h.2.2
      exact mul_le_mul hle (mul_le_mul hle (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) (by positivity))
        (by positivity [periodicDyadicScale_pos z₀.1]) (by positivity)
    dsimp only [K]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hB)
      (Real.sqrt_nonneg _)) (by positivity)
  rw [periodicComplexVelocityModeSum_ownershipClusterVelocityTest_grid_eq_sum,
    sum_periodicDiscreteConvection_by_shell H]
  calc
    _ ≤ ∑ k ∈ S, K * Real.sqrt (E k) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hEach k hk)
    _ = K * ∑ k ∈ S, (1 : ℝ) * Real.sqrt (E k) := by simp only [Finset.mul_sum, one_mul]
    _ ≤ K * (Real.sqrt N * Real.sqrt (∑ k ∈ S, E k)) := by
      have hh := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun k => Real.sqrt (E k))
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Real.sq_sqrt (hE₀ _)] at hh
      exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast hCount)) (Real.sqrt_nonneg _))) hK
    _ = _ := by rw [hPow]; dsimp only [K, amp, d]; ring

#print axioms exists_card_bound_periodicDyadicScales_in_relative_window
#print axioms norm_periodicComplexVelocityModeSum_collaredOwnershipCluster_le

end NavierStokes
