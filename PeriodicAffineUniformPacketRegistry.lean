import PeriodicAffineMovingPhysicalSource

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 2500000 in
/-- One spatial packet list captures every charged moving affine test
    with the specified two-input support and source norm bound, uniformly
    over regular subintervals of the horizon. -/
theorem SolvesOn.exists_affineMoving_uniform_packetRegistry
    {T ν horizon charge bound M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hprefix : horizon < T) (hcharge : 0 < charge) (hbound : 0 < bound)
    (S : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ {a t origin : ℝ}, 0 ≤ a → a < t → t ≤ horizon →
      ∀ (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
        (Ψ : ℝ → Space → Space) (c : ℂ),
      let g := fun q => c • affineMovingResidualPhysicalTest scale origin M S center e Ψ q
      ∀ hg : MemLp g 2 (ownershipTimeMeasure a t), ‖hg.toLp g‖ ≤ bound →
        charge ≤ ‖∫ q in Ioc a t, ⟪g q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ →
        ∃ P : Finset OwnershipInteractionPacketIndex,
          (∀ z ∈ P, z.2 ∈ J ∧
            (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
            (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
          (charge / (2 * bound)) ^ 2 ≤
            ∑ z ∈ P, ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q,
              normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2 := by
  obtain ⟨J, hJ⟩ := hu.exists_spatialChargeRegistry_on_prefix hprefix hcharge hbound (affineResidualInputPairs M S)
  refine ⟨J, ?_⟩
  intro a t origin ha hat ht scale center e Ψ c g hg hnorm hwork
  have hsupport : ∀ᵐ q ∂ownershipTimeMeasure a t, ∀ z ∉ affineResidualInputPairs M S,
      physicalPeriodicSourceBasis.repr (g q) z = 0 := by
    filter_upwards with q z hz
    change physicalPeriodicSourceBasis.repr (c • affineMovingResidualPhysicalTest scale origin M S center e Ψ q) z = 0
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply]
    have hz' : physicalPeriodicSourceBasis.repr (affineMovingResidualPhysicalTest scale origin M S center e Ψ q) z = 0 :=
      finitePeriodicSourceTest_one_repr_eq_zero_of_notMem (affineResidualInputPairs M S) _ z hz
    rw [hz', smul_zero]
  have hspan (q : ℝ) (_hq : q ∈ Ioc a t) (z : OwnershipSpatialSourceIndex)
      (hz : ¬((ownershipInputPacketModes z.1 ∩ annularCutoffModes M).Nonempty ∧
        (ownershipInputPacketModes z.2 ∩ S).Nonempty)) : ⟪physicalSourcePacketAtom z, g q⟫_ℂ = 0 :=
    by
      change ⟪physicalSourcePacketAtom z, c • affineMovingResidualPhysicalTest scale origin M S center e Ψ q⟫_ℂ = 0
      rw [inner_smul_right, affineMovingResidualPhysicalTest_packet_eq_zero_of_disjoint scale origin M S center e Ψ q z hz, mul_zero]
  exact hJ ha hat ht g hg hnorm hsupport
    (fun z => (ownershipInputPacketModes z.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2 ∩ S).Nonempty) hspan hwork

end NavierStokes
