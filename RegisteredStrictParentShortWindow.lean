import RegisteredStrictParentTwoLow

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- On a uniform short normalized window, two below-floor inputs cannot
    carry the prescribed bundle charge, so a preassigned strict parent fires. -/
theorem SolvesOn.exists_uniform_short_registered_strictParent
    {T ν r d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : r ∈ Ico 0 T) (hd : 0 < d) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ η > (0 : ℝ),
    ∀ scale ≥ Λ, ∀ horizon < T, ∀ J : Finset OwnershipSpatialSourceIndex,
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ start q : ℝ, r ≤ start → start < q → q ≤ horizon →
    scale ^ 2 * (q - start) ≤ η →
    ∀ (P : Finset OwnershipInteractionPacketIndex) (cutoff : ℝ),
      (∀ z ∈ P, z.2 ∈ J) →
      (∀ z ∈ P, ∀ second : Bool,
        (ownershipInputPacketModes (if second then z.2.2 else z.2.1) ∩ annularCutoffModes cutoff).Nonempty) →
      d ^ 2 ≤ affineBundleChargeSq hu start q P →
      ∃ second : Bool, ∃ Q ⊆ P,
        d ^ 2 / 4 ≤ affineBundleChargeSq hu start q Q ∧
        (∀ z ∈ Q, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale)
          (if second then z.2.2 else z.2.1)) ∧
        ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineStrictParentAtLevel hu r q level x ∧
          ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * cutoff := by
  let δ := d ^ 2 / 2
  let C := (cellEnergy 0 u₀) ^ 2 / (4096 : ℝ) ^ 2
  let η := δ / (C + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hden : 0 < C + 1 := by linarith
  have hη : 0 < η := div_pos hδ hden
  have hsmall : C * η < δ := by
    dsimp only [η]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  obtain ⟨level, hlevel, Λ, hΛ, hparents⟩ := hu.exists_uniform_registered_strictParent_or_twoLow hν hr hd
  refine ⟨level, hlevel, Λ, hΛ, η, hη, ?_⟩
  intro scale hscale horizon hh J
  obtain ⟨events, hevents, hcases⟩ := hparents scale hscale horizon hh J
  refine ⟨events, hevents, ?_⟩
  intro start q hrs hsq hqh hlen P cutoff hJ hcut hmass
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans hscale)
  have hlen' : q - start ≤ η / scale ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hscale₀)).mpr
    simpa only [mul_comm] using hlen
  have hfloorSq : (4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 2 = scale / 4096 := by
    have hsqrt := Real.sq_sqrt hscale₀.le
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    nlinarith [hsqrt]
  have hscaleEq : ((4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 2 * cellEnergy 0 u₀) ^ 2 *
      (η / scale ^ 2) = C * η := by
    rw [hfloorSq]
    dsimp only [C]
    field_simp [hscale₀.ne']
    <;> ring
  have hshort : ((4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 2 * cellEnergy 0 u₀) ^ 2 *
      (q - start) < d ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left hlen' (sq_nonneg _)).trans_lt (hscaleEq.le.trans_lt hsmall)
  rcases hcases start q hrs hsq hqh P cutoff hJ hcut hmass with hparent | hlow
  · exact hparent
  · exact ((not_le_of_gt hshort) hlow).elim

end NavierStokes
