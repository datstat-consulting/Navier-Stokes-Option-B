import PeriodicSourceProjectionCoefficient
import PeriodicAffineUniformLowPair

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

private theorem inner_physicalSourcePacketAtom_basis_eq_zero_of_no_input_pair
    (z : OwnershipSpatialSourceIndex) (i : PeriodicSourceIndex)
    (hdis : ¬(i.1.1 ∈ ownershipInputPacketModes z.1 ∧ i.2.1 ∈ ownershipInputPacketModes z.2)) :
    ⟪physicalSourcePacketAtom z, physicalPeriodicSourceBasis i⟫_ℂ = 0 := by
  rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply,
    physicalPeriodicSourceBasis_repr, physicalSourcePacketAtom_fourier]
  by_cases h₁ : i.1.1 ∈ ownershipInputPacketModes z.1
  · have h₂ : i.2.1 ∉ ownershipInputPacketModes z.2 := fun h => hdis ⟨h₁, h⟩
    rw [ownershipInputPacketFourier_eq_zero_of_notMem z.2 i.2.1 i.2.2 h₂, mul_zero, map_zero]
  · rw [ownershipInputPacketFourier_eq_zero_of_notMem z.1 i.1.1 i.1.2 h₁, zero_mul, map_zero]

/-- A finite projection of an output-band-supported test is orthogonal to
    every interaction packet whose two inputs both lie below the floor. -/
theorem inner_projectedPhysicalSource_eq_zero_of_twoLow_output_gap
    {floor lower : ℝ} (hfloor : 0 < floor) (hgap : 8 * floor ≤ lower)
    (O : Finset WaveVector) (hO : ∀ k ∈ O, lower ≤ frequencyMagnitude k)
    (D : Finset PeriodicSourceIndex) (G : PhysicalPeriodicSource)
    (hG : ∀ i : PeriodicSourceIndex, i.1.1 + i.2.1 ∉ O → physicalPeriodicSourceBasis.repr G i = 0)
    (z : OwnershipSpatialSourceIndex)
    (hbelow : ¬ ownershipInputPacketAboveFloor floor z.1 ∧ ¬ ownershipInputPacketAboveFloor floor z.2) :
    ⟪physicalSourcePacketAtom z, physicalSourceFourierProjection D G⟫_ℂ = 0 := by
  classical
  let F := physicalSourceFourierProjection D G
  have hsupp : ∀ i ∉ D, physicalPeriodicSourceBasis.repr F i = 0 :=
    fun i hi => physicalSourceFourierProjection_repr_eq_zero_of_notMem D G i hi
  have hout : ∀ i : PeriodicSourceIndex, i.1.1 + i.2.1 ∉ O → physicalPeriodicSourceBasis.repr F i = 0 := by
    intro i hi
    exact physicalSourceFourierProjection_preserves_support D G
      {j : PeriodicSourceIndex | j.1.1 + j.2.1 ∈ O} hG i hi
  have hsum : (∑ i ∈ D, physicalPeriodicSourceBasis.repr F i • physicalPeriodicSourceBasis i) = F := by
    calc
      _ = ∑' i, physicalPeriodicSourceBasis.repr F i • physicalPeriodicSourceBasis i := by
        symm
        apply tsum_eq_sum
        intro i hi
        rw [hsupp i hi, zero_smul]
      _ = F := (physicalPeriodicSourceBasis.hasSum_repr F).tsum_eq
  change ⟪physicalSourcePacketAtom z, F⟫_ℂ = 0
  conv_lhs => rw [← hsum]
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hpair : i.1.1 ∈ ownershipInputPacketModes z.1 ∧ i.2.1 ∈ ownershipInputPacketModes z.2
  · have hleft := ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor z.1 hbelow.1 i.1.1 hpair.1
    have hright := ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor z.2 hbelow.2 i.2.1 hpair.2
    have hnot : i.1.1 + i.2.1 ∉ O := by
      intro hiO
      have hupper := frequencyMagnitude_add_le i.1.1 i.2.1
      have hlower := hO _ hiO
      linarith
    rw [hout i hnot, zero_smul, inner_zero_right]
  · rw [inner_smul_right, inner_physicalSourcePacketAtom_basis_eq_zero_of_no_input_pair z i hpair, mul_zero]

end NavierStokes
