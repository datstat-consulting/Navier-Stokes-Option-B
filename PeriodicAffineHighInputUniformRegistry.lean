import PeriodicAffineTwoLowHighPacket
import PeriodicAffineUniformPacketRegistry

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- One prefix registry captures the high-input test for every moving chart
    and every regular ownership subinterval, with two-low packets excluded. -/
theorem SolvesOn.exists_affineHighInput_uniform_packetRegistry
    {T ν horizon charge bound M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hprefix : horizon < T) (hcharge : 0 < charge) (hbound : 0 < bound)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ {a hit origin floor : ℝ}, 0 ≤ a → a < hit → hit ≤ horizon → 0 < floor → 4 * floor ≤ M →
      ∀ (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
        (Ψ : ℝ → Space → Space) (c : ℂ),
      let g := fun q => c • (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
        affineMovingResidualPhysicalTest scale origin (4 * floor)
          (S ∩ annularCutoffModes (4 * floor)) center e Ψ q)
      ∀ hg : MemLp g 2 (ownershipTimeMeasure a hit), ‖hg.toLp g‖ ≤ bound →
        charge ≤ ‖∫ q in Ioc a hit, ⟪g q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        (charge / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu a hit P := by
  classical
  obtain ⟨J, hJ⟩ := hu.exists_spatialChargeRegistry_on_prefix hprefix hcharge hbound (affineResidualInputPairs M S)
  refine ⟨J, ?_⟩
  intro a hit origin floor ha hahit hhit hfloor hcut scale center e Ψ c g hg hnorm hwork
  let low := 4 * floor
  let slow := S ∩ annularCutoffModes low
  have hDsub : annularCutoffModes low ⊆ annularCutoffModes M := by
    intro n hn
    obtain ⟨hn0, hnle⟩ := mem_annularCutoffModes.mp hn
    exact mem_annularCutoffModes.mpr ⟨hn0, hnle.trans hcut⟩
  have hpairsub : affineResidualInputPairs low slow ⊆ affineResidualInputPairs M S := by
    rw [← affineResidualInputPairs_inter_twoLow hcut S]
    exact Finset.inter_subset_left
  have hsupport : ∀ᵐ q ∂ownershipTimeMeasure a hit, ∀ z ∉ affineResidualInputPairs M S,
      physicalPeriodicSourceBasis.repr (g q) z = 0 := by
    filter_upwards with q z hz
    have hzl : z ∉ affineResidualInputPairs low slow := fun h => hz (hpairsub h)
    change physicalPeriodicSourceBasis.repr (c •
      (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
       affineMovingResidualPhysicalTest scale origin low slow center e Ψ q)) z = 0
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, map_sub, lp.coeFn_sub, Pi.sub_apply]
    have hz₁ := finitePeriodicSourceTest_one_repr_eq_zero_of_notMem (affineResidualInputPairs M S)
      (affineResidualSourceKernel scale (e (normalizedTime scale origin q))
        (center (normalizedTime scale origin q)) (Ψ (normalizedTime scale origin q))) z hz
    have hz₂ := finitePeriodicSourceTest_one_repr_eq_zero_of_notMem (affineResidualInputPairs low slow)
      (affineResidualSourceKernel scale (e (normalizedTime scale origin q))
        (center (normalizedTime scale origin q)) (Ψ (normalizedTime scale origin q))) z hzl
    change physicalPeriodicSourceBasis.repr (affineMovingResidualPhysicalTest scale origin M S center e Ψ q) z = 0 at hz₁
    change physicalPeriodicSourceBasis.repr (affineMovingResidualPhysicalTest scale origin low slow center e Ψ q) z = 0 at hz₂
    rw [hz₁, hz₂, sub_self, smul_zero]
  let admissible (z : OwnershipSpatialSourceIndex) :=
    (ownershipInputPacketModes z.1 ∩ annularCutoffModes M).Nonempty ∧
    (ownershipInputPacketModes z.2 ∩ S).Nonempty ∧
    (ownershipInputPacketAboveFloor floor z.1 ∨ ownershipInputPacketAboveFloor floor z.2)
  have hspan (q : ℝ) (_hq : q ∈ Ioc a hit) (z : OwnershipSpatialSourceIndex)
      (hz : ¬ admissible z) : ⟪physicalSourcePacketAtom z, g q⟫_ℂ = 0 := by
    have hzero : ⟪physicalSourcePacketAtom z,
        affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
          affineMovingResidualPhysicalTest scale origin low slow center e Ψ q⟫_ℂ = 0 := by
      by_cases hover : (ownershipInputPacketModes z.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2 ∩ S).Nonempty
      · have hbelow : ¬ ownershipInputPacketAboveFloor floor z.1 ∧
            ¬ ownershipInputPacketAboveFloor floor z.2 := by
          constructor
          · intro h
            exact hz ⟨hover.1, hover.2, Or.inl h⟩
          · intro h
            exact hz ⟨hover.1, hover.2, Or.inr h⟩
        exact affineMovingResidualPhysicalTest_sub_twoLow_packet_eq_zero hfloor hcut scale origin S hS
          center e Ψ q z hbelow.1 hbelow.2
      · have hlowdis : ¬((ownershipInputPacketModes z.1 ∩ annularCutoffModes low).Nonempty ∧
            (ownershipInputPacketModes z.2 ∩ slow).Nonempty) := by
          rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
          exact hover ⟨⟨n, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hn).1, hDsub (Finset.mem_inter.mp hn).2⟩⟩,
            ⟨m, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hm).2).1⟩⟩⟩
        rw [inner_sub_right,
          affineMovingResidualPhysicalTest_packet_eq_zero_of_disjoint scale origin M S center e Ψ q z hover,
          affineMovingResidualPhysicalTest_packet_eq_zero_of_disjoint scale origin low slow center e Ψ q z hlowdis,
          sub_self]
    change ⟪physicalSourcePacketAtom z, c • _⟫_ℂ = 0
    rw [inner_smul_right, hzero, mul_zero]
  exact hJ ha hahit hhit g hg hnorm hsupport admissible hspan hwork

end NavierStokes
