import PeriodicRecordedAffineAnnularPowerOwnedReplay
import PeriodicRegisteredStrictParents
import PeriodicChargedHighOutputParent

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3400000 in
/-- Before the chart or the owned interval is chosen, assign one finite
    list of spatial labels and one list of parent events. A charged test
    with the retained two-input support selects a strict parent in those
    lists on the same physical window. -/
theorem SolvesOn.exists_registered_parent_of_annularPowerInput_charge
    {T ν reset charge bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hReset : reset ∈ Ico 0 T) (hCharge : 0 < charge) (hBound : 0 < bound) :
    let d := charge / (2 * bound)
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ root ≥ Λ, ∀ horizon < T, ∀ R : ℝ,
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor root ≤ frequencyMagnitude n) ∧
      ∀ start finish : ℝ, reset ≤ start → start < finish → finish ≤ horizon →
      ∀ M : ℝ, 4 * RecurrentBlockBandExit.heatInputFloor root < M →
      ∀ (test : ℝ → PhysicalPeriodicSource) (hTest : MemLp test 2 (ownershipTimeMeasure start finish)),
        ‖hTest.toLp test‖ ≤ bound →
        (∀ τ ∈ Ioc start finish, ∀ i : PeriodicSourceIndex,
          (i ∉ annularCutoffInputPairs R ∨ frequencyMagnitude i.1.1 < M) →
          physicalPeriodicSourceBasis.repr (test τ) i = 0) →
        charge ≤ |∫ τ in Ioc start finish, (⟪test τ, normalizedFourierSourceAt hu zero_lt_one 0 τ⟫_ℂ).re| →
        ∃ Q : Finset OwnershipInteractionPacketIndex,
          (∀ j ∈ Q, j.2 ∈ J ∧ ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor root) j.2.1) ∧
          d ^ 2 ≤ affineBundleChargeSq hu start finish Q ∧
        ∃ second : Bool, ∃ P ⊆ Q,
          d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish P ∧
          ∃ x ∈ events, x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
            AffineStrictParentAtLevel hu reset finish level x ∧
            ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * R := by
  intro d
  have hd : 0 < d := div_pos hCharge (mul_pos (by norm_num) hBound)
  obtain ⟨level, hLevel, Λ, hΛ, hParents⟩ := hu.exists_uniform_strict_registered_packet_parents hν hReset hd
  refine ⟨level, hLevel, Λ, hΛ, ?_⟩
  intro root hRoot horizon hHorizon R
  let pairs := annularCutoffInputPairs R
  obtain ⟨J, hRegistry⟩ := hu.exists_spatialChargeRegistry_on_prefix hHorizon hCharge hBound pairs
  obtain ⟨events, hEvents, hParent⟩ := hParents root hRoot horizon hHorizon J
  refine ⟨J, events, hEvents, ?_⟩
  intro start finish hStart hOrder hFinish M hM test hTest hNorm hSupport hWork
  let S := annularCutoffModes R
  let D := S.filter (fun n => M ≤ frequencyMagnitude n)
  let kept := pairs.filter (fun i => M ≤ frequencyMagnitude i.1.1)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let admissible (j : OwnershipSpatialSourceIndex) :=
    (ownershipInputPacketModes j.1 ∩ D).Nonempty ∧ (ownershipInputPacketModes j.2 ∩ S).Nonempty
  have hStart₀ := hReset.1.trans hStart
  have hFinishT := hFinish.trans_lt hHorizon
  have hSuppPairs : ∀ᵐ τ ∂ownershipTimeMeasure start finish, ∀ i ∉ pairs,
      physicalPeriodicSourceBasis.repr (test τ) i = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := start) (b := finish))] with τ hτ
    exact fun i hi => hSupport τ hτ i (Or.inl hi)
  have hSpan (τ : ℝ) (hτ : τ ∈ Ioc start finish) (j : OwnershipSpatialSourceIndex) (hj : ¬ admissible j) :
      ⟪physicalSourcePacketAtom j, test τ⟫_ℂ = 0 := by
    apply inner_physicalSourcePacketAtom_eq_zero_of_disjoint_input_support D S kept _ (test τ) _ j hj
    · intro i hi
      obtain ⟨hPair, hFreq⟩ := Finset.mem_filter.mp hi
      obtain ⟨hL, hR⟩ := mem_annularCutoffInputPairs.mp hPair
      exact ⟨Finset.mem_filter.mpr ⟨hL, hFreq⟩, hR⟩
    · intro i hi
      apply hSupport τ hτ i
      by_cases hPair : i ∈ pairs
      · exact Or.inr (lt_of_not_ge (fun hFreq => hi (Finset.mem_filter.mpr ⟨hPair, hFreq⟩)))
      · exact Or.inl hPair
  have hF : MemLp F 2 (ownershipTimeMeasure start finish) := hu.memLp_physicalPeriodicSource hStart₀ hFinishT
  have hInner : IntegrableOn (fun τ => ⟪test τ, F τ⟫_ℂ) (Ioc start finish) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hTest.toLp test) (hF.toLp F)).congr ?_
    filter_upwards [hTest.coeFn_toLp, hF.coeFn_toLp] with τ hτ hτ'
    rw [hτ, hτ']
  have hWork' : charge ≤ ‖∫ τ in Ioc start finish, ⟪test τ, F τ⟫_ℂ‖ := by
    refine hWork.trans ?_
    have hRead := Complex.reCLM.integral_comp_comm hInner
    change (∫ τ in Ioc start finish, (⟪test τ, F τ⟫_ℂ).re) =
        (∫ τ in Ioc start finish, ⟪test τ, F τ⟫_ℂ).re at hRead
    rw [hRead]
    exact Complex.abs_re_le_norm _
  obtain ⟨Q, hQ, hMass⟩ := hRegistry hStart₀ hOrder hFinish test hTest hNorm hSuppPairs admissible hSpan hWork'
  have hRootPos : 0 < root := zero_lt_one.trans_le (hΛ.trans hRoot)
  have hFloorPos : 0 < RecurrentBlockBandExit.heatInputFloor root := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    positivity
  have hQHigh (j : OwnershipInteractionPacketIndex) (hj : j ∈ Q) :
      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor root) j.2.1 := by
    obtain ⟨n, hn⟩ := (hQ j hj).2.1
    have hFrac : 16 * RecurrentBlockBandExit.heatInputFloor root / 4 =
        4 * RecurrentBlockBandExit.heatInputFloor root := by ring
    have hStrict : 16 * RecurrentBlockBandExit.heatInputFloor root / 4 < frequencyMagnitude n :=
      hFrac.trans_lt (hM.trans_le (Finset.mem_filter.mp (Finset.mem_inter.mp hn).2).2)
    have hh := ownershipInputPacketAboveFloor_of_contact (mul_pos (by norm_num) hFloorPos) j.2.1
      ⟨n, (Finset.mem_inter.mp hn).1, hStrict⟩
    simpa only [show 16 * RecurrentBlockBandExit.heatInputFloor root / 16 =
      RecurrentBlockBandExit.heatInputFloor root by ring] using hh
  refine ⟨Q, fun j hj => ⟨(hQ j hj).1, hQHigh j hj⟩, hMass, ?_⟩
  obtain ⟨second, P, hPQ, _, hPMass, x, hx, hX, hStrict⟩ := hParent start finish hStart hOrder hFinish
    Q (fun j hj => (hQ j hj).1) (fun j hj => Or.inl (hQHigh j hj)) hMass
  refine ⟨second, P, hPQ, hPMass, x, hx, hX, hStrict, ?_⟩
  rw [hX]
  intro n hn
  obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  have hK := (hQ k (hPQ hk)).2
  apply ownershipInputPacket_frequency_le_of_cutoff_overlap _ hn
  cases second
  · obtain ⟨m, hm⟩ := hK.1
    exact ⟨m, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1, (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).1⟩⟩
  · exact hK.2

#print axioms SolvesOn.exists_registered_parent_of_annularPowerInput_charge

end NavierStokes
