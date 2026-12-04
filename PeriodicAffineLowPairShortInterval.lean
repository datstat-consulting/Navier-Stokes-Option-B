import PeriodicDynamicAffineHighLowCoverage
import PeriodicLowPairFrequencyBound
import AnnularRecurrentParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A cluster supported below a finite frequency has gradient power at
    most the squared frequency times the initial kinetic energy. -/
theorem SolvesOn.ownershipInputClusterPower_le_initialEnergy_cutoff
    {T ν t K : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T)
    (hK : 0 ≤ K) (S : Finset OwnershipInputPacketIndex)
    (hfreq : ∀ n ∈ ownershipInputClusterModes S, frequencyMagnitude n ≤ K) :
    hu.ownershipInputClusterPower S t ≤ K ^ 2 * cellEnergy 0 u₀ := by
  let D := ownershipInputClusterModes S
  let w (x : Space) := u (x, t)
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hsum := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 0
  have henergy : (∑ n ∈ D, velocityModeEnergy w n) ≤ cellEnergy 0 u₀ :=
    (hsum.summable.sum_le_tsum D (fun n _ => velocityModeEnergy_nonneg w n)).trans
      (hsum.tsum_eq.trans_le (cellEnergy_le_initial hu hν ht 0))
  calc
    _ ≤ ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy w n :=
      hu.ownershipInputClusterPower_le_bandGradient ht S
    _ ≤ ∑ n ∈ D, K ^ 2 * velocityModeEnergy w n := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (frequencyMagnitude_nonneg n) (hfreq n hn) 2) (velocityModeEnergy_nonneg w n)
    _ = K ^ 2 * ∑ n ∈ D, velocityModeEnergy w n := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)

set_option maxHeartbeats 4000000 in
/-- A low first-input cluster paired with a prefix-bounded second input
    has source charge proportional to the physical interval length. -/
theorem SolvesOn.affineBundleChargeSq_le_lowPair_short_interval
    {T ν r q floor cutoff : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hr : 0 ≤ r) (hrq : r < q) (hq : q < T) (hfloor : 0 < floor) (hcutoff : 0 ≤ cutoff)
    (P : Finset OwnershipInteractionPacketIndex)
    (hfirst : ∀ z ∈ P, ¬ ownershipInputPacketAboveFloor floor z.2.1)
    (hsecond : ∀ z ∈ P, (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes cutoff).Nonempty) :
    affineBundleChargeSq hu r q P ≤
      ((4 * floor) ^ 2 * cellEnergy 0 u₀) * ((4 * cutoff) ^ 2 * cellEnergy 0 u₀) * (q - r) := by
  classical
  let S₀ := P.image (fun z => z.2.1)
  let S₁ := P.image (fun z => z.2.2)
  let E := cellEnergy 0 u₀
  let A := (4 * floor) ^ 2 * E
  let B := (4 * cutoff) ^ 2 * E
  have hE : 0 ≤ E := cellEnergy_nonneg 0 u₀
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) hE
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) hE
  have hS₀ (n : WaveVector) (hn : n ∈ ownershipInputClusterModes S₀) : frequencyMagnitude n ≤ 4 * floor := by
    obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact (ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor z.2.1 (hfirst z hz) n hn).le
  have hS₁ (n : WaveVector) (hn : n ∈ ownershipInputClusterModes S₁) : frequencyMagnitude n ≤ 4 * cutoff := by
    obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hsecond z hz) hn
  have hpow₀ (t : ℝ) (ht : t ∈ Icc r q) : hu.ownershipInputClusterPower S₀ t ≤ A :=
    hu.ownershipInputClusterPower_le_initialEnergy_cutoff hν ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
      (by positivity) S₀ hS₀
  have hpow₁ (t : ℝ) (ht : t ∈ Icc r q) : hu.ownershipInputClusterPower S₁ t ≤ B :=
    hu.ownershipInputClusterPower_le_initialEnergy_cutoff hν ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
      (by positivity) S₁ hS₁
  have hnonneg₀ (t : ℝ) : 0 ≤ hu.ownershipInputClusterPower S₀ t :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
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
    _ ≤ ∫ _ in r..q, A * B := intervalIntegral.integral_mono_on hrq.le hInt intervalIntegrable_const
      (fun t ht => mul_le_mul (hpow₀ t ht) (hpow₁ t ht) (hnonneg₁ t) hA)
    _ = A * B * (q - r) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring

end NavierStokes
