import PeriodicCoreWindowStrictParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 7000000 in
/-- A finite spatial source registry determines a finite, fixed-level
    strict-parent registry for charged core windows after the reset. -/
theorem SolvesOn.exists_uniform_strict_core_packet_parents
    {T ν reset d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hreset : reset ∈ Ico 0 T) (hd : 0 < d) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ rootScale ≥ Λ, ∀ horizon < T,
    ∀ J : Finset OwnershipSpatialSourceIndex,
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor rootScale ≤ frequencyMagnitude n) ∧
      ∀ (scale origin ρ : ℝ), 0 < scale → 0 < ρ →
      RecurrentBlockBandExit.heatInputFloor rootScale ≤ ρ * scale / 16 →
      ∀ (O : Finset WaveVector), (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) →
      ∀ (s : ℝ), s ≤ horizon →
      ∀ q ∈ Ioo (normalizedTime scale origin reset) (normalizedTime scale origin s),
      ∀ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
        (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) →
      d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s packets →
      ∃ second : Bool, ∃ P ⊆ packets,
        (∀ j ∈ P, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale)
          (if second then j.2.2 else j.2.1)) ∧
        d ^ 2 / 2 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s P ∧
        ∃ x ∈ events, x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu reset s level x := by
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
  intro scale origin ρ hscale hρ hfloor O hlo s hs q hq packets hlabels hmass
  let start := physicalTime scale origin q
  have hrs : reset ≤ start := (physicalTime_normalizedTime hscale.ne' origin reset).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le)
  have hstart : 0 ≤ start := hreset.1.trans hrs
  have hstart_lt : start < s := by
    have hfactor : 0 < scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hscale)
    calc
      start < physicalTime scale origin (normalizedTime scale origin s) := by
        dsimp only [start, physicalTime]
        linarith [mul_lt_mul_of_pos_left hq.2 hfactor]
      _ = s := physicalTime_normalizedTime hscale.ne' origin s
  have hbudget : (∫ t in Ioc start s, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
    (hu.integral_gradientSquared_le_initial_budget hν hstart hstart_lt.le (hs.trans_lt hh)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hU : ∀ j ∈ packets, j.2.1 ∈ U ∧ j.2.2 ∈ U := by
    intro j hj
    have hJ := (hlabels j hj).1
    constructor
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hJ)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hJ)
  have hhigh : ∀ j ∈ packets,
      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.1 ∨
      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.2 := by
    intro j hj
    left
    have hcore := ownershipInputPacketAboveFloor_of_core_contact (mul_pos hρ hscale) O hlo j.2.1 (hlabels j hj).2.1
    exact fun n hn => hfloor.trans (hcore n hn)
  exact hparents start s hrs hstart_lt hs packets hU hhigh hbudget hmass

end NavierStokes
