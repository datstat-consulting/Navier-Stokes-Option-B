import PeriodicRegisteredDynamicSaturation
import PeriodicRegisteredHighWindow

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- Resolution supplied by a saturated receiver for registered packet
    bundles with an above-floor input in every pair. -/
def RegisteredHighWindowResolution {T ν reset scale d level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent) (current : ℝ) : Prop :=
  ∀ start finish : ℝ, reset ≤ start → start < finish → finish ≤ current →
  ∀ packets : Finset OwnershipInteractionPacketIndex,
    (∀ j ∈ packets, j.2 ∈ J) →
    (∀ j ∈ packets, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.1 ∨
      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.2) →
    d ^ 2 ≤ affineBundleChargeSq hu start finish packets →
    ∃ second : Bool, ∃ P ⊆ packets,
      d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish P ∧
      ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
        AffineStrictParentAtLevel hu reset finish level x

/-- A charged registered bundle has an active strict parent or its low-low
    part satisfies the explicit two-low lower bound. -/
theorem SolvesOn.registeredWindow_active_parent_or_twoLow
    {T ν reset scale d level current start finish : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hreset : 0 ≤ reset) (hscale : 0 < scale) (hd : 0 < d)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := scale) (d := d / Real.sqrt 2)
      (level := level) hu J events active current)
    (hstart : reset ≤ start) (hinterval : start < finish) (hcurrent : finish ≤ current) (hfinish : finish < T)
    (packets : Finset OwnershipInteractionPacketIndex) (hlabels : ∀ j ∈ packets, j.2 ∈ J)
    (hmass : d ^ 2 ≤ affineBundleChargeSq hu start finish packets) :
    (∃ second : Bool, ∃ P ⊆ packets,
      d ^ 2 / 4 ≤ affineBundleChargeSq hu start finish P ∧
      ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
        AffineStrictParentAtLevel hu reset finish level x) ∨
    d ^ 2 / 2 ≤ ((4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 2 * cellEnergy 0 u₀) ^ 2 * (finish - start) := by
  have hfloor : 0 < RecurrentBlockBandExit.heatInputFloor scale := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    positivity
  have hdsq : (d / Real.sqrt 2) ^ 2 = d ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  rcases hu.registeredPacketBundle_high_or_twoLow hν (hreset.trans hstart) hinterval hfinish hfloor packets hmass with
    ⟨Q, hQP, hhigh, hQmass⟩ | hlow
  · left
    have hQlabels : ∀ j ∈ Q, j.2 ∈ J := fun j hj => hlabels j (hQP hj)
    have hQmass' : (d / Real.sqrt 2) ^ 2 ≤ affineBundleChargeSq hu start finish Q := by
      rw [hdsq]
      exact hQmass
    obtain ⟨second, P, hPQ, hPmass, x, hx, hxactive, hxP, hstrict⟩ :=
      hresolution start finish hstart hinterval hcurrent Q hQlabels hhigh hQmass'
    refine ⟨second, P, hPQ.trans hQP, ?_, x, hx, hxactive, hxP, hstrict⟩
    rw [hdsq] at hPmass
    linarith only [hPmass]
  · exact Or.inr hlow

/-- A fixed short parabolic window eliminates the two-low alternative and
    yields an active strict parent from every charged registered bundle. -/
theorem SolvesOn.exists_uniform_registeredWindow_active_parent
    {T ν reset d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hreset : 0 ≤ reset) (hd : 0 < d) :
    ∃ η > (0 : ℝ), ∀ scale ≥ (1 : ℝ), ∀ (level current start finish : ℝ)
      (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent),
      RegisteredHighWindowResolution (reset := reset) (scale := scale) (d := d / Real.sqrt 2)
        (level := level) hu J events active current →
      reset ≤ start → start < finish → finish ≤ current → finish < T →
      scale ^ 2 * (finish - start) ≤ η →
      ∀ packets : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ packets, j.2 ∈ J) → d ^ 2 ≤ affineBundleChargeSq hu start finish packets →
      ∃ second : Bool, ∃ P ⊆ packets,
        d ^ 2 / 4 ≤ affineBundleChargeSq hu start finish P ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu reset finish level x := by
  obtain ⟨η, hη, hhigh⟩ := hu.exists_uniform_registeredPacket_high_window hν hd
  refine ⟨η, hη, ?_⟩
  intro scale hscale level current start finish J events active hresolution hstart hinterval hcurrent hfinish hwindow
    packets hlabels hmass
  have hdsq : (d / Real.sqrt 2) ^ 2 = d ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨Q, hQP, hQhigh, hQmass⟩ :=
    hhigh scale hscale start finish (hreset.trans hstart) hinterval hfinish hwindow packets hmass
  have hQlabels : ∀ j ∈ Q, j.2 ∈ J := fun j hj => hlabels j (hQP hj)
  have hQmass' : (d / Real.sqrt 2) ^ 2 ≤ affineBundleChargeSq hu start finish Q := by
    rw [hdsq]
    exact hQmass
  obtain ⟨second, P, hPQ, hPmass, x, hx, hxactive, hxP, hstrict⟩ :=
    hresolution start finish hstart hinterval hcurrent Q hQlabels hQhigh hQmass'
  refine ⟨second, P, hPQ.trans hQP, ?_, x, hx, hxactive, hxP, hstrict⟩
  rw [hdsq] at hPmass
  linarith only [hPmass]

end NavierStokes
