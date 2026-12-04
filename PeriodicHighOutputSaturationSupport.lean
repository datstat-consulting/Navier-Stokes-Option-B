import PeriodicHighOutputSourceRegistry
import PeriodicRegisteredWindowResolution


open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Registered high-input packets of the displayed charge force an active
    strict parent before the receiver hit. -/
theorem SolvesOn.highOutputPackets_have_active_parent
    {T ν reset scale charge bound level current start finish : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hcharge : 0 < charge) (hbound : 0 < bound)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := scale)
      (d := (charge / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current)
    (hstart : reset ≤ start) (hinterval : start < finish) (hcurrent : finish ≤ current)
    (packets : Finset OwnershipInteractionPacketIndex)
    (hlabels : ∀ j ∈ packets, j.2 ∈ J ∧
      (ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.1 ∨
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.2))
    (hmass : (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu start finish packets) :
    let d := charge / (4 * bound)
    ∃ second : Bool, ∃ P ⊆ packets,
      d ^ 2 / 4 ≤ affineBundleChargeSq hu start finish P ∧
      ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
        AffineStrictParentAtLevel hu reset finish level x := by
  intro d
  have hdsq : (d / Real.sqrt 2) ^ 2 = d ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hmass' : (d / Real.sqrt 2) ^ 2 ≤ affineBundleChargeSq hu start finish packets := by
    rw [hdsq]
    have hdpos : 0 < d := by dsimp only [d]; positivity
    nlinarith [sq_nonneg d]
  obtain ⟨second, P, hP, hPmass, x, hx, hxactive, hxP, hstrict⟩ :=
    hresolution start finish hstart hinterval hcurrent packets (fun j hj => (hlabels j hj).1)
      (fun j hj => (hlabels j hj).2) hmass'
  refine ⟨second, P, hP, ?_, x, hx, hxactive, hxP, hstrict⟩
  rw [hdsq] at hPmass
  linarith only [hPmass]

/-- The high-input packet conclusion applies to the actual backward
    crossing interval. -/
theorem SolvesOn.highOutputPackets_at_crossing_have_active_parent
    {T ν scale origin r s current q charge bound level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hcharge : 0 < charge) (hbound : 0 < bound) (hcurrent : s ≤ current)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hresolution : RegisteredHighWindowResolution (reset := r) (scale := scale)
      (d := (charge / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current)
    (hq : q ∈ Ioo (normalizedTime scale origin r) (normalizedTime scale origin s))
    (packets : Finset OwnershipInteractionPacketIndex)
    (hlabels : ∀ j ∈ packets, j.2 ∈ J ∧
      (ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.1 ∨
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.2))
    (hmass : (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s packets) :
    ∃ second : Bool, ∃ P ⊆ packets,
      (charge / (4 * bound)) ^ 2 / 4 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s P ∧
      ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
        AffineStrictParentAtLevel hu r s level x := by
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
  exact hu.highOutputPackets_have_active_parent hcharge hbound J events active hresolution
    hstart hstarts hcurrent packets hlabels hmass

end NavierStokes


open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Output-separated coverage persists on any shorter regular horizon. -/
theorem HighOutputPhysicalL2SourceCoverage.mono_horizon
    {T ν horizon shorter charge bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {J : Finset OwnershipSpatialSourceIndex}
    (hcoverage : HighOutputPhysicalL2SourceCoverage hu horizon charge bound J) (hshort : shorter ≤ horizon) :
    HighOutputPhysicalL2SourceCoverage hu shorter charge bound J := by
  intro a b floor lower ha hab hb hfloor hgap O hO G hG hnorm hsupport hwork
  exact hcoverage ha hab (hb.trans hshort) hfloor hgap O hO G hG hnorm hsupport hwork

end NavierStokes


open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxHeartbeats 12000000 in
/-- One source registry and dynamic saturation cover unrestricted,
    core-supported, and output-separated charged tests before the receiver hit. -/
theorem exists_recurrent_highOutput_unified_source_stage_history
    {charge bound : ℝ} (hν : 0 < ν) (hrreg : r ∈ Ico 0 T)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    let d := charge / (4 * bound)
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ s < T,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Register,
      UnrestrictedPhysicalL2SourceCoverage hu s charge bound J ∧
      SupportedPhysicalL2SourceCoverage hu s charge bound J ∧
      HighOutputPhysicalL2SourceCoverage hu s charge bound J ∧
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ (B floor exitCharge detector testConstant aboveTestConstant b payment : ℝ)
      (seeds : Finset WaveVector)
      (exit : RecurrentBlockBandExit hu r s scale B floor exitCharge detector testConstant aboveTestConstant seeds)
      (regs : exit.RegeneratedInputRegistries b payment) (basePoint : Space),
    ∀ (ret : RegeneratedRetest regs basePoint) (N : ℕ) (M radius τ : ℝ), 0 < M →
      let wide := ret.addSourceEvents events
      ∀ (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
        (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius),
      ∀ (A : ℝ) (hA : 0 ≤ A) (shells : Register → Finset ℕ) (hshells : ∀ active, shells active ⊆ Finset.range N),
      ∀ (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ),
        0 < H → 0 < τ →
        (∀ active ⊆ wide.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q) →
      ∀ initial ⊆ wide.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
        split.DynamicWitnessedHistory wide chart A hA shells hshells cells hit H
          (fun _ q x => RegisteredWindowParentWitness (reset := r) (rootScale := scale)
            (d := d / Real.sqrt 2) (level := level) hu J events q x) initial final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        RegisteredHighWindowResolution (reset := r) (scale := scale) (d := d / Real.sqrt 2)
          (level := level) hu J events final q ∧
        ∀ start finish : ℝ, r ≤ start → start < finish → finish ≤ q →
        ∀ (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure start finish)),
          ‖hG.toLp G‖ ≤ bound →
          charge ≤ |∫ t in Ioc start finish, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
          ∃ packets : Finset OwnershipInteractionPacketIndex,
            (∀ j ∈ packets, j.2 ∈ J) ∧ d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
            ((∃ second : Bool, ∃ P ⊆ packets,
                d ^ 2 / 4 ≤ affineBundleChargeSq hu start finish P ∧
                ∃ x ∈ events, x ∈ final ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
                  AffineStrictParentAtLevel hu r finish level x) ∨
              d ^ 2 / 2 ≤ ((4 * heatInputFloor scale) ^ 2 * cellEnergy 0 u₀) ^ 2 * (finish - start)) := by
  intro d
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdsmall : 0 < d / Real.sqrt 2 := by positivity
  obtain ⟨level, hlevel, Λ, hΛ, hstage⟩ :=
    exists_recurrent_registered_chargedWindow_stage_history (hu := hu) hν hrreg hdsmall
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale s hs
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans hscale)
  obtain ⟨J, hsource, hsupported, hhighOutput⟩ := hu.exists_highOutputUnifiedPhysicalSourceCoverage hs hcharge hbound
  obtain ⟨events, hevents, hsaturation⟩ := hstage scale hscale s hs J
  refine ⟨J, events, hsource, hsupported, hhighOutput, hevents, ?_⟩
  intro B floor exitCharge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
    ret N M radius τ hM wide queue split chart A hA shells hshells cells hit H hH hτ hfind initial hinit
  obtain ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, _hgood, hparents⟩ :=
    hsaturation B floor exitCharge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
      ret N M radius τ hM queue split chart A hA shells hshells cells hit H hH hτ hfind initial hinit
  have hresolution : RegisteredHighWindowResolution (reset := r) (scale := scale) (d := d / Real.sqrt 2)
      (level := level) hu J events final q := hparents
  refine ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hresolution, ?_⟩
  intro start finish hstart hinterval hfinish G hG hnorm hcharge'
  have hfinishS : finish ≤ s := hfinish.trans hq.2.le
  have hstart₀ : 0 ≤ start := hrreg.1.trans hstart
  obtain ⟨packets, hlabels, hmass⟩ := hsource hstart₀ hinterval hfinishS G hG hnorm hcharge'
  have hmass' : d ^ 2 ≤ affineBundleChargeSq hu start finish packets := hmass
  refine ⟨packets, hlabels, hmass', ?_⟩
  exact hu.registeredWindow_active_parent_or_twoLow hν.le hrreg.1 hscale₀ hd J events final hresolution
    hstart hinterval hfinish (hfinishS.trans_lt hs) packets hlabels hmass'

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
