import PeriodicCoreStrictRegistry

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- Every charged registered packet bundle whose pairs each contain an
    above-floor input has a strict parent in a list fixed for that registry. -/
theorem SolvesOn.exists_uniform_strict_registered_packet_parents
    {T ν reset d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hreset : reset ∈ Ico 0 T) (hd : 0 < d) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ rootScale ≥ Λ, ∀ horizon < T,
    ∀ J : Finset OwnershipSpatialSourceIndex,
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor rootScale ≤ frequencyMagnitude n) ∧
      ∀ start finish : ℝ, reset ≤ start → start < finish → finish ≤ horizon →
      ∀ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J) →
      (∀ j ∈ packets,
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.1 ∨
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.2) →
      d ^ 2 ≤ affineBundleChargeSq hu start finish packets →
      ∃ second : Bool, ∃ P ⊆ packets,
        (∀ j ∈ P, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale)
          (if second then j.2.2 else j.2.1)) ∧
        d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish P ∧
        ∃ x ∈ events, x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu reset finish level x := by
  let W := 1 + (cellEnergy 0 u₀ / 2) / ν
  have hW : 0 < W := by
    have henergy := cellEnergy_nonneg 0 u₀
    dsimp only [W]
    positivity
  obtain ⟨level, hlevel, Λ, hΛ, hstage⟩ := hu.exists_uniform_strict_charged_window_parents hreset hd hW
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro rootScale hroot horizon hh J
  let U := ownershipRegistryInputLabels J
  obtain ⟨events, hevents, hparents⟩ := hstage rootScale hroot horizon hh U
  refine ⟨events, hevents, ?_⟩
  intro start finish hstartReset hstartFinish hfinishHorizon packets hlabels hhigh hmass
  have hstart : 0 ≤ start := hreset.1.trans hstartReset
  have hbudget : (∫ t in Ioc start finish, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
    (hu.integral_gradientSquared_le_initial_budget hν hstart hstartFinish.le (hfinishHorizon.trans_lt hh)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hU : ∀ j ∈ packets, j.2.1 ∈ U ∧ j.2.2 ∈ U := by
    intro j hj
    have hJ := hlabels j hj
    constructor
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hJ)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hJ)
  exact hparents start finish hstartReset hstartFinish hfinishHorizon packets hU hhigh hbudget hmass

end NavierStokes
