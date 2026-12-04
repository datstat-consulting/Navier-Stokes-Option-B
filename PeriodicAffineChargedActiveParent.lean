import PeriodicAffineLowPairScaleDecay

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- An active high parent together with the complete source bundle and
    the charged subbundle that selected that parent. -/
def AffineChargedActiveHighParent {T ν origin hit M d bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (events highEvents active : Finset FloorTaylorEvent) : Prop :=
  ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
    (∀ z ∈ P, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
    (d / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu origin hit P ∧
    (∃ x ∈ events, x.1 = recurrentOwnershipInputs P ∧ AffineGlobalParent hu origin hit x) ∧
    ∃ second : Bool, ∃ Q ⊆ P, (d / (2 * bound)) ^ 2 / 4 ≤ affineBundleChargeSq hu origin hit Q ∧
      ∃ x ∈ highEvents, x ∈ active ∧
        x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧ AffineGlobalParent hu origin hit x

/-- Excluding the low pair retains the exact charged subbundle rather
    than only the existence of an active input parent. -/
theorem AffineHighLowWitness.charged_active_parent_of_small_lowPair
    {T ν origin hit M d bound floor cutoff : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex}
    {events highEvents active : Finset FloorTaylorEvent}
    (hν : 0 ≤ ν) (horigin : 0 ≤ origin) (hhit : origin < hit) (hT : hit < T)
    (hfloor : 0 < floor) (hcutoff : 0 ≤ cutoff) (hS : S ⊆ annularCutoffModes cutoff)
    (hsmall : ((4 * floor) ^ 2 * cellEnergy 0 u₀) *
      ((4 * cutoff) ^ 2 * cellEnergy 0 u₀) * (hit - origin) < (d / (2 * bound)) ^ 2 / 2)
    (h : AffineHighLowWitness (origin := origin) (hit := hit) (M := M) (d := d) (bound := bound)
      (floor := floor) hu S J events highEvents active) :
    AffineChargedActiveHighParent (origin := origin) (hit := hit) (M := M) (d := d) (bound := bound)
      hu S J events highEvents active := by
  obtain ⟨P, hPne, hP, hPmass, hwhole, hsplit⟩ := h
  rcases hsplit with ⟨second, Q, hQP, hQmass, x, hx, hcluster, hglobal, hactive⟩ | ⟨Q, hQP, hbelow, hQmass⟩
  · exact ⟨P, hPne, hP, hPmass, hwhole, second, Q, hQP, hQmass, x, hx, hactive, hcluster, hglobal⟩
  · have hsecond (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) :
        (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes cutoff).Nonempty := by
      obtain ⟨n, hn⟩ := (hP z (hQP hz)).2.2
      exact ⟨n, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hn).1, hS (Finset.mem_inter.mp hn).2⟩⟩
    have hcharge := hu.affineBundleChargeSq_le_lowPair_short_interval hν horigin hhit hT hfloor hcutoff Q
      (fun z hz => (hbelow z hz).1) hsecond
    exact ((not_le_of_gt hsmall) (hQmass.trans hcharge)).elim

/-- For a fixed finite prefix, large root scale excludes low-pair charge
    while retaining the parent and its exact positive-charge subbundle. -/
theorem SolvesOn.exists_affineHighLow_chargedActiveParent
    {T ν duration d bound : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hduration : 0 ≤ duration) (hd : 0 < d) (hbound : 0 < bound)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ origin : ℝ, 0 ≤ origin →
      ∀ t ∈ Ioc 0 duration, physicalTime scale origin t < T →
      ∀ (M : ℝ) (J : Finset OwnershipSpatialSourceIndex) (events highEvents active : Finset FloorTaylorEvent),
      AffineHighLowWitness (origin := origin) (hit := physicalTime scale origin t)
        (M := M) (d := d) (bound := bound) (floor := RecurrentBlockBandExit.heatInputFloor scale)
        hu S J events highEvents active →
      AffineChargedActiveHighParent (origin := origin) (hit := physicalTime scale origin t)
        (M := M) (d := d) (bound := bound) hu S J events highEvents active := by
  obtain ⟨cutoff, hcutoff, hsub⟩ := exists_annularCutoff_contains_finite S hS
  obtain ⟨Λ, hΛ, hsmall⟩ := exists_affineLowPair_scale_threshold
    (energy := cellEnergy 0 u₀) (cellEnergy_nonneg 0 u₀) hcutoff hduration hd hbound
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale origin horigin t ht hT M J events highEvents active hwitness
  let a : ℝ := scale
  have ha : 0 < a := zero_lt_one.trans_le (hΛ.trans hscale)
  have htime : origin < physicalTime scale origin t := by
    dsimp only [physicalTime]
    have h := mul_pos (sq_pos_of_pos (inv_pos.mpr ha)) ht.1
    linarith
  have hfloor : 0 < RecurrentBlockBandExit.heatInputFloor a := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    positivity
  have hlen : physicalTime scale origin t - origin ≤ duration / a ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg a⁻¹)
    dsimp only [physicalTime]
    simpa only [add_sub_cancel_right, inv_pow, div_eq_mul_inv, mul_comm] using h
  have hcoef : 0 ≤ ((4 * RecurrentBlockBandExit.heatInputFloor a) ^ 2 * cellEnergy 0 u₀) *
      ((4 * cutoff) ^ 2 * cellEnergy 0 u₀) := by
    have hE := cellEnergy_nonneg 0 u₀
    positivity
  have hsmall' : ((4 * RecurrentBlockBandExit.heatInputFloor a) ^ 2 * cellEnergy 0 u₀) *
      ((4 * cutoff) ^ 2 * cellEnergy 0 u₀) * (physicalTime scale origin t - origin) <
        (d / (2 * bound)) ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left hlen hcoef).trans_lt (hsmall a hscale)
  exact hwitness.charged_active_parent_of_small_lowPair hν horigin htime hT hfloor hcutoff hsub hsmall'

end NavierStokes
