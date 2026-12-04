import PeriodicAffineTwoLowHighPacket

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- A charged high-input moving test yields packets with at least one
    above-floor input, together with their physical source charge. -/
theorem SolvesOn.exists_affineHighInput_packet_charge
    {T ν origin hit floor M charge bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (horigin : 0 ≤ origin) (hhit : origin < hit) (hT : hit < T)
    (hfloor : 0 < floor) (hcut : 4 * floor ≤ M) (hcharge : 0 < charge)
    (scale : ℝˣ) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (c : ℂ)
    (hg : MemLp (fun q => c •
      (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
       affineMovingResidualPhysicalTest scale origin (4 * floor)
         (S ∩ annularCutoffModes (4 * floor)) center e Ψ q)) 2 (ownershipTimeMeasure origin hit))
    (hbound : ‖hg.toLp (fun q => c •
      (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
       affineMovingResidualPhysicalTest scale origin (4 * floor)
         (S ∩ annularCutoffModes (4 * floor)) center e Ψ q))‖ ≤ bound)
    (hwork : charge ≤ ‖∫ q in Ioc origin hit, ⟪c •
      (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
       affineMovingResidualPhysicalTest scale origin (4 * floor)
         (S ∩ annularCutoffModes (4 * floor)) center e Ψ q),
         normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖) :
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ P, ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2) ∧
      charge ^ 2 / 2 ≤ bound ^ 2 * affineBundleChargeSq hu origin hit P := by
  classical
  let g (q : ℝ) := c • (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
    affineMovingResidualPhysicalTest scale origin (4 * floor)
      (S ∩ annularCutoffModes (4 * floor)) center e Ψ q)
  let admissible (z : OwnershipSpatialSourceIndex) :=
    ownershipInputPacketAboveFloor floor z.1 ∨ ownershipInputPacketAboveFloor floor z.2
  have hspan (q : ℝ) (_hq : q ∈ Ioc origin hit) (z : OwnershipSpatialSourceIndex)
      (hz : ¬ admissible z) : ⟪physicalSourcePacketAtom z, g q⟫_ℂ = 0 := by
    have hbelow₀ : ¬ ownershipInputPacketAboveFloor floor z.1 := fun h => hz (Or.inl h)
    have hbelow₁ : ¬ ownershipInputPacketAboveFloor floor z.2 := fun h => hz (Or.inr h)
    change ⟪physicalSourcePacketAtom z, c • _⟫_ℂ = 0
    rw [inner_smul_right,
      affineMovingResidualPhysicalTest_sub_twoLow_packet_eq_zero hfloor hcut scale origin S hS center e Ψ q z hbelow₀ hbelow₁,
      mul_zero]
  obtain ⟨P, hP, hmass⟩ := hu.exists_spatially_supported_ownership_packet_charge
    horigin hhit hT hcharge admissible g hg hbound hspan hwork
  exact ⟨P, hP, hmass⟩

end NavierStokes
