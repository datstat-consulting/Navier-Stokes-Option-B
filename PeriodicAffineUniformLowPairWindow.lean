import PeriodicAffineUniformLowPair
import PeriodicAffineChargedActiveParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A positive normalized window can be chosen before the prefix, root,
    and origin so that two below-floor inputs cannot carry the required
    source charge on that window. -/
theorem SolvesOn.exists_uniform_affineChargedParent_window
    {T ν d bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hd : 0 < d) (hbound : 0 < bound) :
    ∃ η > (0 : ℝ), ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → ∀ origin : ℝ, 0 ≤ origin →
      ∀ t ∈ Ioc 0 η, physicalTime scale origin t < T →
      ∀ (M : ℝ) (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
        (events highEvents active : Finset FloorTaylorEvent),
      AffineHighLowWitness (origin := origin) (hit := physicalTime scale origin t)
        (M := M) (d := d) (bound := bound) (floor := RecurrentBlockBandExit.heatInputFloor scale)
        hu S J events highEvents active →
      AffineChargedActiveHighParent (origin := origin) (hit := physicalTime scale origin t)
        (M := M) (d := d) (bound := bound) hu S J events highEvents active := by
  let δ := (d / (2 * bound)) ^ 2 / 2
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
  intro scale hscale origin horigin t ht hT M S J events highEvents active hwitness
  let a : ℝ := scale
  have ha : 0 < a := zero_lt_one.trans_le hscale
  have htime : origin < physicalTime scale origin t := by
    dsimp only [physicalTime]
    have h := mul_pos (sq_pos_of_pos (inv_pos.mpr ha)) ht.1
    linarith
  have hfloor : 0 < RecurrentBlockBandExit.heatInputFloor a := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    positivity
  have hlen : physicalTime scale origin t - origin ≤ η / a ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg a⁻¹)
    dsimp only [physicalTime]
    simpa only [add_sub_cancel_right, inv_pow, div_eq_mul_inv, mul_comm] using h
  have hfloorSq : (4 * RecurrentBlockBandExit.heatInputFloor a) ^ 2 = a / 4096 := by
    have hsqrt := Real.sq_sqrt ha.le
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    nlinarith [hsqrt]
  have hscaleEq : ((4 * RecurrentBlockBandExit.heatInputFloor a) ^ 2 * cellEnergy 0 u₀) ^ 2 *
      (η / a ^ 2) = C * η := by
    rw [hfloorSq]
    dsimp only [C]
    field_simp [ha.ne']
    <;> ring
  have hshort : ((4 * RecurrentBlockBandExit.heatInputFloor a) ^ 2 * cellEnergy 0 u₀) ^ 2 *
      (physicalTime scale origin t - origin) < δ :=
    (mul_le_mul_of_nonneg_left hlen (sq_nonneg _)).trans_lt (hscaleEq.le.trans_lt hsmall)
  obtain ⟨P, hPne, hP, hPmass, hwhole, hsplit⟩ := hwitness
  rcases hsplit with ⟨second, Q, hQP, hQmass, x, hx, hcluster, hglobal, hactive⟩ | ⟨Q, hQP, hbelow, hQmass⟩
  · exact ⟨P, hPne, hP, hPmass, hwhole, second, Q, hQP, hQmass, x, hx, hactive, hcluster, hglobal⟩
  · have hupper := hu.affineBundleChargeSq_le_twoLow_short_interval hν horigin htime hT hfloor Q hbelow
    exact ((not_le_of_gt hshort) (hQmass.trans hupper)).elim

end NavierStokes
