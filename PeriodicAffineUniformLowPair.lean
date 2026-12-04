import PeriodicAffineLowPairShortInterval

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- A bundle with both input packets below the floor has charge bounded
    solely by the initial energy, the floor, and the interval length. -/
theorem SolvesOn.affineBundleChargeSq_le_twoLow_short_interval
    {T ν r q floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hr : 0 ≤ r) (hrq : r < q) (hq : q < T) (hfloor : 0 < floor)
    (P : Finset OwnershipInteractionPacketIndex)
    (hbelow : ∀ z ∈ P, ¬ ownershipInputPacketAboveFloor floor z.2.1 ∧
      ¬ ownershipInputPacketAboveFloor floor z.2.2) :
    affineBundleChargeSq hu r q P ≤ ((4 * floor) ^ 2 * cellEnergy 0 u₀) ^ 2 * (q - r) := by
  classical
  let S₀ := P.image (fun z => z.2.1)
  let S₁ := P.image (fun z => z.2.2)
  let A := (4 * floor) ^ 2 * cellEnergy 0 u₀
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (cellEnergy_nonneg 0 u₀)
  have hS₀ (n : WaveVector) (hn : n ∈ ownershipInputClusterModes S₀) : frequencyMagnitude n ≤ 4 * floor := by
    obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact (ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor z.2.1 (hbelow z hz).1 n hn).le
  have hS₁ (n : WaveVector) (hn : n ∈ ownershipInputClusterModes S₁) : frequencyMagnitude n ≤ 4 * floor := by
    obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact (ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor z.2.2 (hbelow z hz).2 n hn).le
  have hpow₀ (t : ℝ) (ht : t ∈ Icc r q) : hu.ownershipInputClusterPower S₀ t ≤ A :=
    hu.ownershipInputClusterPower_le_initialEnergy_cutoff hν ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
      (by positivity) S₀ hS₀
  have hpow₁ (t : ℝ) (ht : t ∈ Icc r q) : hu.ownershipInputClusterPower S₁ t ≤ A :=
    hu.ownershipInputClusterPower_le_initialEnergy_cutoff hν ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
      (by positivity) S₁ hS₁
  have hnonneg₁ (t : ℝ) : 0 ≤ hu.ownershipInputClusterPower S₁ t :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hInt : IntervalIntegrable (fun t => hu.ownershipInputClusterPower S₀ t * hu.ownershipInputClusterPower S₁ t)
      volume r q :=
    (((hu.continuousOn_ownershipInputClusterPower hq S₀).mul
      (hu.continuousOn_ownershipInputClusterPower hq S₁)).mono (Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc hrq.le
  have hpacket := hu.sum_ownership_packet_charge_sq_on_le_input_powers hr hrq hq P S₀ S₁
    (fun z hz => ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩)
    (Ioc r q) measurableSet_Ioc (Subset.refl _)
  change affineBundleChargeSq hu r q P ≤ _ at hpacket
  refine hpacket.trans ?_
  rw [← intervalIntegral.integral_of_le hrq.le]
  calc
    _ ≤ ∫ _ in r..q, A * A := intervalIntegral.integral_mono_on hrq.le hInt intervalIntegrable_const
      (fun t ht => mul_le_mul (hpow₀ t ht) (hpow₁ t ht) (hnonneg₁ t) hA)
    _ = A ^ 2 * (q - r) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring

end NavierStokes
