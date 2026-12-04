import PeriodicRegisteredWindowResolution

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- A registered packet bundle on the backward crossing window either
    selects an active strict parent or forces the quantitative two-low bound. -/
theorem SolvesOn.registeredPackets_at_crossing_active_parent_or_twoLow
    {T ν scale origin r s current q d level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hcurrent : s ≤ current) (hd : 0 < d)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hresolution : RegisteredHighWindowResolution (reset := r) (scale := scale) (d := d / Real.sqrt 2)
      (level := level) hu J events active current)
    (hq : q ∈ Ioo (normalizedTime scale origin r) (normalizedTime scale origin s))
    (packets : Finset OwnershipInteractionPacketIndex) (hlabels : ∀ j ∈ packets, j.2 ∈ J)
    (hmass : d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s packets) :
    (∃ second : Bool, ∃ P ⊆ packets,
      d ^ 2 / 4 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s P ∧
      ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
        AffineStrictParentAtLevel hu r s level x) ∨
    d ^ 2 / 2 ≤ ((4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 2 * cellEnergy 0 u₀) ^ 2 *
      (s - physicalTime scale origin q) := by
  let start := physicalTime scale origin q
  have hstart : r ≤ start := (physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le)
  have hstarts : start < s := by
    have hfactor : 0 < scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hscale)
    calc
      start < physicalTime scale origin (normalizedTime scale origin s) := by
        dsimp only [start, physicalTime]
        linarith [mul_lt_mul_of_pos_left hq.2 hfactor]
      _ = s := physicalTime_normalizedTime hscale.ne' origin s
  exact hu.registeredWindow_active_parent_or_twoLow hν hr hscale hd J events active hresolution
    hstart hstarts hcurrent hs packets hlabels hmass

/-- A uniform bound on the normalized crossing-window length rules out the
    two-low alternative and yields an active strict parent. -/
theorem SolvesOn.exists_uniform_registeredPackets_crossing_parent
    {T ν r d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hd : 0 < d) :
    ∃ η > (0 : ℝ), ∀ scale ≥ (1 : ℝ), ∀ origin s current q level : ℝ,
      s < T → s ≤ current →
      q ∈ Ioo (normalizedTime scale origin r) (normalizedTime scale origin s) →
      normalizedTime scale origin s - q ≤ η →
      ∀ (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent),
      RegisteredHighWindowResolution (reset := r) (scale := scale) (d := d / Real.sqrt 2)
        (level := level) hu J events active current →
      ∀ packets : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ packets, j.2 ∈ J) → d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s packets →
      ∃ second : Bool, ∃ P ⊆ packets,
        d ^ 2 / 4 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s P ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu r s level x := by
  obtain ⟨η, hη, hparent⟩ := hu.exists_uniform_registeredWindow_active_parent hν hr hd
  refine ⟨η, hη, ?_⟩
  intro scale hscale origin s current q level hs hcurrent hq hwidth J events active hresolution packets hlabels hmass
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  let start := physicalTime scale origin q
  have hstart : r ≤ start := (physicalTime_normalizedTime hscale₀.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le)
  have hstarts : start < s := by
    have hfactor : 0 < scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hscale₀)
    calc
      start < physicalTime scale origin (normalizedTime scale origin s) := by
        dsimp only [start, physicalTime]
        linarith [mul_lt_mul_of_pos_left hq.2 hfactor]
      _ = s := physicalTime_normalizedTime hscale₀.ne' origin s
  have hclock : normalizedTime scale origin start = q := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale₀.ne']
    <;> ring
  have hwindow : scale ^ 2 * (s - start) ≤ η := by
    calc
      _ = normalizedTime scale origin s - normalizedTime scale origin start := by
        dsimp only [normalizedTime]
        ring
      _ = normalizedTime scale origin s - q := by rw [hclock]
      _ ≤ η := hwidth
  exact hparent scale hscale level current start s J events active hresolution
    hstart hstarts hcurrent hs hwindow packets hlabels hmass

end NavierStokes
