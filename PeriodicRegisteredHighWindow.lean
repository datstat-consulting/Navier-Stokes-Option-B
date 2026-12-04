import PeriodicRegisteredHighLowSplit

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- A uniformly chosen short parabolic window forces at least half of a
    charged bundle's mass onto pairs with an above-floor input. -/
theorem SolvesOn.exists_uniform_registeredPacket_high_window
    {T ν d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hd : 0 < d) :
    ∃ η > (0 : ℝ), ∀ scale ≥ (1 : ℝ), ∀ start finish : ℝ,
      0 ≤ start → start < finish → finish < T → scale ^ 2 * (finish - start) ≤ η →
      ∀ P : Finset OwnershipInteractionPacketIndex, d ^ 2 ≤ affineBundleChargeSq hu start finish P →
      ∃ Q ⊆ P,
        (∀ j ∈ Q, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.1 ∨
          ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.2) ∧
        d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish Q := by
  let δ := d ^ 2 / 2
  let C := (cellEnergy 0 u₀) ^ 2 / (4096 : ℝ) ^ 2
  let η := δ / (C + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hden : 0 < C + 1 := by linarith
  have hη : 0 < η := div_pos hδ hden
  have hsmall : C * η < δ := by
    dsimp only [η]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  refine ⟨η, hη, ?_⟩
  intro scale hscale start finish hstart hinterval hfinish hwindow P hmass
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hfloor : 0 < RecurrentBlockBandExit.heatInputFloor scale := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    positivity
  have hlen : finish - start ≤ η / scale ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    simpa only [mul_comm] using hwindow
  have hfloorSq : (4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 2 = scale / 4096 := by
    have hsqrt := Real.sq_sqrt ha.le
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    nlinarith [hsqrt]
  have hscaleEq : ((4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 2 * cellEnergy 0 u₀) ^ 2 *
      (η / scale ^ 2) = C * η := by
    rw [hfloorSq]
    dsimp only [C]
    field_simp [ha.ne']
    <;> ring
  have hshort : ((4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 2 * cellEnergy 0 u₀) ^ 2 *
      (finish - start) < δ :=
    (mul_le_mul_of_nonneg_left hlen (sq_nonneg _)).trans_lt (hscaleEq.le.trans_lt hsmall)
  rcases hu.registeredPacketBundle_high_or_twoLow hν hstart hinterval hfinish hfloor P hmass with hhigh | hlow
  · exact hhigh
  · exact ((not_le_of_gt hshort) hlow).elim

end NavierStokes
