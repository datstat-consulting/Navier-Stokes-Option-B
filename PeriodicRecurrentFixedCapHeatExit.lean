import PeriodicRecurrentUnpaidHeatExit
import PeriodicReceiverSourceExpansion

open Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

private theorem HasHeatQueueParent.uses_inherited_or_registered
    {ret : RegeneratedRetest regs basePoint} {q : ℝ} {P : Finset OwnershipInputPacketIndex}
    (h : ret.HasHeatQueueParent q P) :
    ret.HasHeatQueueParent q P (· = none) ∨
      ∃ x ∈ ret.heatEvents, ret.HasHeatQueueParent q P (· = some x) := by
  obtain ⟨S, hS, t, ht, cutoff, hcutoff, hvelocity, hreset | hrecord⟩ := h
  · exact Or.inl ⟨S, hS, t, ht, cutoff, hcutoff, hvelocity, Or.inl ⟨hreset.1, rfl⟩⟩
  obtain ⟨hrecord, R, hR, α, hα, hradius, hside, hband, v, hvs, hvsol, hunit, hpair, hwork⟩ := hrecord
  rcases hwork with hinherited | hinput
  · exact Or.inl ⟨S, hS, t, ht, cutoff, hcutoff, hvelocity,
      Or.inr ⟨hrecord, R, hR, α, hα, hradius, hside, hband, v, hvs, hvsol, hunit, hpair,
        Or.inl ⟨hinherited.1, rfl⟩⟩⟩
  · obtain ⟨hpackets, hinput, x, hx, _, hqueue, hne, htime, hinputBand, hinputParent⟩ := hinput
    exact Or.inr ⟨x, hx, S, hS, t, ht, cutoff, hcutoff, hvelocity,
      Or.inr ⟨hrecord, R, hR, α, hα, hradius, hside, hband, v, hvs, hvsol, hunit, hpair,
        Or.inr ⟨hpackets, hinput, x, hx, rfl, hqueue, hne, htime, hinputBand, hinputParent⟩⟩⟩

/-- The final crossing of the fixed-cap signed retest retains its actual
    payment or outside-input source. In the latter case the heat test uses
    the reset, an already active event, or a strict earlier lower-side
    record. The latter record is fresh in the final active set and can be
    admitted to the enlarged hull when it lies above the heat floor. -/
theorem _root_.NavierStokes.RecurrentBlockBandExit.RegeneratedInputRegistries.fixedCapRetest_final_heat_exit
    {initial : Finset FloorTaylorEvent} {terminal calibration : ℝ}
    (h : regs.HasFixedCapRetest basePoint initial terminal calibration)
    (hB : 1 ≤ B) (hfloor : 1 ≤ min floor (heatInputFloor scale / 4) / 2) (hr : 0 ≤ r) (hs : s < T) :
    ∃ ret : RegeneratedRetest regs basePoint, ∃ S : Finset FloorTaylorEvent → Finset ℕ,
    ∃ hS : ∀ active, S active ⊆ Finset.range ret.cutoff,
      ret.HasFixedCapFloorWork S hS (max b r) terminal calibration ∧
      ∃ history : List (Finset FloorTaylorEvent),
        let final := (initial :: history).getLast (by simp)
        (initial :: history).IsChain (ret.Inserts S hS) ∧
        (∀ active ∈ initial :: history, active ⊆ ret.events) ∧
        ∃ i ∈ ret.cells, ∃ q ∈ Ioo r s, ret.FirstCrossing S hS final i q ∧
          (ret.Pays q ∨ ∃ P, ret.OutsideInputCluster final q P ∧
            (ret.HasHeatQueueParent q P (· = none) ∨
              ∃ x ∈ ret.heatEvents, ret.HasHeatQueueParent q P (· = some x) ∧
                (x ∈ final ∨ ∃ U ⊆ P, ∃ t : ℝ, (U, t) ∈ ret.sideRecords ∧ (U, t) ∉ final ∧ x.2 ∈ Ico r t ∧
                  AffineStrictParentAtLevel hu r q (ret.frontier / 2) (U, t) ∧
                  HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (8 * floor)
                    (fun a => u (a, z.2)) z.1) r t (2 * floor) (ret.frontier / 2) U ∧
                  ((U, t) ∈ (ret.addSourceEvents ret.sideRecords).admittedHeatEvents ∨
                    ∃ n ∈ ownershipInputClusterModes U, frequencyMagnitude n < heatInputFloor scale)))) := by
  classical
  obtain ⟨ret, S, hS, hcert, hcap, _⟩ := h
  obtain ⟨_, _, _, _, history, hchain, hvalid, _, i, hi, q, hfirst, hdone, _⟩ := hcert
  have hqr : q ∈ Ioo r s := by
    obtain ⟨stop, hstop, hq, _⟩ := hfirst
    exact ⟨hq.1, hq.2.trans_le hstop.2⟩
  refine ⟨ret, S, hS, hcap, history, hchain, hvalid, i, hi, q, hqr, hfirst, ?_⟩
  by_cases hpay : ret.Pays q
  · exact Or.inl hpay
  obtain ⟨_, P, hP, _, hheat⟩ := hdone.resolve_left hpay
  refine Or.inr ⟨P, hP, ?_⟩
  rcases hheat.uses_inherited_or_registered with hinherited | ⟨x, hx, hevent⟩
  · exact Or.inl hinherited
  · have hcutoff := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hfloor
    have hlower : 1 ≤ 2 * floor := by linarith [hcutoff.trans (min_le_left _ _)]
    refine Or.inr ⟨x, hx, hevent, ?_⟩
    rcases hdone.heatEvent_active_or_strict_lowFrequencyParent hpay hB hlower hr (hqr.2.trans hs) hP hevent with
      hactive | ⟨U, hU, t, hrecord, htime, hparent, hvelocity⟩
    · exact Or.inl hactive
    refine Or.inr ⟨U, hU, t, hrecord, ?_, htime, hparent, hvelocity,
      ret.addSourceEvents_admitted_or_below ret.sideRecords hrecord⟩
    intro hactive
    obtain ⟨j, hj⟩ := hparent.1
    have hmark : j ∈ floorTaylorQueueMarks ((initial :: history).getLast (by simp)) :=
      Finset.mem_biUnion.mpr ⟨(U, t), hactive, hj⟩
    exact (hP.1.2.2.1 j (hU hj)).1 hmark

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
