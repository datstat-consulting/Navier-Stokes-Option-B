import PeriodicRecurrentRegeneratedRetest
import PeriodicAffineStrictHighParents

open Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

/-- At an unpaid final retest, an actual recovered heat event is already
    active, or its earlier lower-side detector is a strict first crossing
    in the retest's side registry. The lower-side detector also tests the
    same velocity after the low-frequency projection. -/
theorem DoneAt.heatEvent_active_or_strict_lowFrequencyParent
    {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
    {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space} {ret : RegeneratedRetest regs basePoint}
    {active : Finset FloorTaylorEvent} {q : ℝ} {P : Finset OwnershipInputPacketIndex} {x : FloorTaylorEvent}
    (h : ret.DoneAt active q) (hpay : ¬ ret.Pays q) (hB : 1 ≤ B) (hfloor : 1 ≤ 2 * floor)
    (hr : 0 ≤ r) (hq : q < T) (hsource : ret.OutsideInputCluster active q P)
    (hheat : ret.HasHeatQueueParent q P (· = some x)) :
    x ∈ active ∨ ∃ S ⊆ P, ∃ t : ℝ, (S, t) ∈ ret.sideRecords ∧ x.2 ∈ Ico r t ∧
      AffineStrictParentAtLevel hu r q (ret.frontier / 2) (S, t) ∧
      HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (8 * floor)
        (fun a => u (a, z.2)) z.1) r t (2 * floor) (ret.frontier / 2) S := by
  classical
  have hroute := hheat
  obtain ⟨S, hS, t, ht, cutoff, _, hvelocity, hreset | hrecord⟩ := hroute
  · have hnone : (none : Option FloorTaylorEvent) = some x := hreset.2
    cases hnone
  obtain ⟨hrecord, _, _, α, hα, _, hside, hband, _, _, _, _, _, hwork⟩ := hrecord
  rcases hwork with hlarge | hin
  · have hnone : (none : Option FloorTaylorEvent) = some x := hlarge.2
    cases hnone
  obtain ⟨_, _, y, hy, heq, _, _, htime, hchildBand, _⟩ := hin
  have hyx : y = x := Option.some.inj heq
  subst y
  rcases hside with hlow | hhigh
  · have hfirst := ret.sideRecords_first (S, t) hrecord
    have hlevel := half_pos ret.frontier_pos
    have hSne : S.Nonempty := by
      by_contra hnone
      have hempty := Finset.not_nonempty_iff_eq_empty.mp hnone
      have hmass := hvelocity.2.1
      rw [hempty] at hmass
      have hzero : ownershipInputClusterModes ∅ = ∅ := by simp [ownershipInputClusterModes]
      rw [hzero, Finset.sum_empty] at hmass
      exact hlevel.not_ge hmass
    have hzero : (0 : WaveVector) ∉ ownershipInputClusterModes S := fun hz =>
      hα.not_ge (by simpa [frequencyMagnitude] using (hband 0 hz).1)
    have hvelocity' : HeatInputVelocityParent u r t (2 * floor) (ret.frontier / 2) S := hlow.1 ▸ hvelocity
    exact Or.inr ⟨S, hS, t, hrecord, htime,
      ⟨hSne, ⟨hfirst.2.1.1, ht.2⟩, hlevel, hfirst.2.2.1, hfirst.2.2.2, 2 * floor, hfloor, hvelocity'⟩,
      hvelocity'.lowFrequencyVelocity (hu := hu) hr ht.1 (ht.2.trans hq) (by linarith) hzero⟩
  · have hscale := zero_le_one.trans e.scale_ge_one
    have hsqrt : Real.sqrt scale ≤ scale := by
      refine Real.sqrt_le_iff.mpr ⟨hscale, ?_⟩
      simpa only [pow_two] using le_mul_of_one_le_right hscale e.scale_ge_one
    have hprod := le_mul_of_one_le_left hscale hB
    have hα_lower : B * scale / 8 ≤ α := by
      rw [hhigh.2]
      exact le_max_right _ _
    have hfloorLower : heatInputFloor scale ≤ α / 16 := by
      dsimp only [heatInputFloor]
      linarith only [hscale, hsqrt, hprod, hα_lower]
    have hadmit : x ∈ ret.admittedHeatEvents :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hy, fun n hn => hfloorLower.trans (hchildBand n hn)⟩
    exact Or.inl (by_contradiction fun hnot => (h.resolve_left hpay).1 x ⟨hadmit, hnot, P, hsource, hheat⟩)

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
