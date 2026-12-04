import PeriodicAffineTwoLowPacketSplit

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The high-input part of a moving affine test is orthogonal to every
    spatial packet whose two inputs lie below the floor. -/
theorem affineMovingResidualPhysicalTest_sub_twoLow_packet_eq_zero
    {floor M : ℝ} (hfloor : 0 < floor) (hcut : 4 * floor ≤ M)
    (scale : ℝˣ) (origin : ℝ) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (q : ℝ)
    (z : OwnershipSpatialSourceIndex)
    (hbelow₀ : ¬ ownershipInputPacketAboveFloor floor z.1)
    (hbelow₁ : ¬ ownershipInputPacketAboveFloor floor z.2) :
    ⟪physicalSourcePacketAtom z,
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
        affineMovingResidualPhysicalTest scale origin (4 * floor)
          (S ∩ annularCutoffModes (4 * floor)) center e Ψ q⟫_ℂ = 0 := by
  have hJ : ∀ i ∈ affineResidualInputPairs M S, i.1.1 ≠ 0 ∧ i.2.1 ≠ 0 := by
    intro i hi
    have hleft := (Finset.mem_product.mp (Finset.mem_product.mp hi).1).1
    have hright := (Finset.mem_product.mp (Finset.mem_product.mp hi).2).1
    exact ⟨(mem_annularCutoffModes.mp hleft).1, fun h => hS (h ▸ hright)⟩
  rw [affineMovingResidualPhysicalTest_sub_twoLow hcut]
  exact inner_physicalSourcePacketAtom_highInputTest_eq_zero hfloor _ hJ _ z hbelow₀ hbelow₁

end NavierStokes
