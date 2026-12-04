import PeriodicAffineOwnedStrictParents
import PeriodicAffineUniformLowPair

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- A charged registered interaction bundle either has a preassigned
    above-floor strict parent or forces the quantitative two-low bound. -/
theorem SolvesOn.exists_uniform_registered_strictParent_or_twoLow
    {T ν r d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : r ∈ Ico 0 T) (hd : 0 < d) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ horizon < T,
    ∀ J : Finset OwnershipSpatialSourceIndex,
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ start q : ℝ, r ≤ start → start < q → q ≤ horizon →
    ∀ (P : Finset OwnershipInteractionPacketIndex) (cutoff : ℝ),
      (∀ z ∈ P, z.2 ∈ J) →
      (∀ z ∈ P, ∀ second : Bool,
        (ownershipInputPacketModes (if second then z.2.2 else z.2.1) ∩ annularCutoffModes cutoff).Nonempty) →
      d ^ 2 ≤ affineBundleChargeSq hu start q P →
      (∃ second : Bool, ∃ Q ⊆ P,
        d ^ 2 / 4 ≤ affineBundleChargeSq hu start q Q ∧
        (∀ z ∈ Q, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale)
          (if second then z.2.2 else z.2.1)) ∧
        ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineStrictParentAtLevel hu r q level x ∧
          ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * cutoff) ∨
      d ^ 2 / 2 ≤ ((4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 2 * cellEnergy 0 u₀) ^ 2 * (q - start) := by
  classical
  let dHigh := d / Real.sqrt 2
  let W := 1 + (cellEnergy 0 u₀ / 2) / ν
  have hdHigh : 0 < dHigh := by dsimp only [dHigh]; positivity
  have hdsq : dHigh ^ 2 = d ^ 2 / 2 := by
    dsimp only [dHigh]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hW : 0 < W := by have hE := cellEnergy_nonneg 0 u₀; dsimp only [W]; positivity
  obtain ⟨level, hlevel, Λ, hΛ, hstrict⟩ :=
    hu.exists_uniform_strict_owned_charged_parents hr hdHigh hW
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale horizon hh J
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans hscale)
  have hbudget (start q : ℝ) (hrs : r ≤ start) (hsq : start < q) (hqh : q ≤ horizon) :
      (∫ t in Ioc start q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
    (hu.integral_gradientSquared_le_initial_budget hν (hr.1.trans hrs) hsq.le (hqh.trans_lt hh)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨events, hevents, hparents⟩ := hstrict scale hscale horizon hh (ownershipInputUniverse J) hbudget
  refine ⟨events, hevents, ?_⟩
  intro start q hrs hsq hqh P cutoff hJ hcut hmass
  let floor := RecurrentBlockBandExit.heatInputFloor scale
  let high (z : OwnershipInteractionPacketIndex) :=
    ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2
  let Q := P.filter high
  let L := P.filter (fun z => ¬ high z)
  have hsplit : affineBundleChargeSq hu start q Q + affineBundleChargeSq hu start q L =
      affineBundleChargeSq hu start q P := by
    exact Finset.sum_filter_add_sum_filter_not P high _
  by_cases hlow : d ^ 2 / 2 ≤ affineBundleChargeSq hu start q L
  · right
    have hfloor : 0 < floor := by
      dsimp only [floor, RecurrentBlockBandExit.heatInputFloor]
      positivity
    have hbelow (z : OwnershipInteractionPacketIndex) (hz : z ∈ L) :
        ¬ ownershipInputPacketAboveFloor floor z.2.1 ∧ ¬ ownershipInputPacketAboveFloor floor z.2.2 := by
      exact not_or.mp (Finset.mem_filter.mp hz).2
    exact hlow.trans (hu.affineBundleChargeSq_le_twoLow_short_interval hν.le (hr.1.trans hrs) hsq
      (hqh.trans_lt hh) hfloor L hbelow)
  · left
    have hQmass : dHigh ^ 2 ≤ affineBundleChargeSq hu start q Q := by
      rw [hdsq]
      linarith only [hmass, hsplit, hlow]
    have hQU (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) :
        z.2.1 ∈ ownershipInputUniverse J ∧ z.2.2 ∈ ownershipInputUniverse J := by
      have hzP := (Finset.mem_filter.mp hz).1
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hJ z hzP)),
        Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hJ z hzP))⟩
    have hQhigh (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : high z :=
      (Finset.mem_filter.mp hz).2
    have hQcut (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) (second : Bool) :=
      hcut z (Finset.mem_filter.mp hz).1 second
    obtain ⟨second, R, hRQ, hRfloor, hRmass, x, hx, hxR, hparent, hxfreq⟩ :=
      hparents start q hrs hsq hqh Q cutoff hQU hQhigh hQcut hQmass
    refine ⟨second, R, hRQ.trans (Finset.filter_subset _ _), ?_, hRfloor, x, hx, hxR, hparent, hxfreq⟩
    rw [hdsq] at hRmass
    linarith only [hRmass]

end NavierStokes
