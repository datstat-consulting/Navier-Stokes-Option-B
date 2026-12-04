import PeriodicRecordedAffineAnnularRecurrentEntry
import PeriodicReceiverSourceExpansion
import PeriodicAffineStrictHighParents

open Set

namespace NavierStokes
namespace RecurrentBlockBandExit.RegeneratedRetest

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
/-- The upper side of the generated band exit has a strict first hit
    after the original reset. Its exact cluster can be added to the
    original receiver with every incident band, while the lower side
    retains its actual power and chronology for the low-frequency route. -/
theorem exists_recurrentEntry_strict_highSide_in_addSourceEvents
    {T ν reset s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    {original : RecurrentBlockBandExit hu reset s root B floor charge detector testConstant aboveTestConstant seeds}
    {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
    (ret : RegeneratedRetest regs basePoint) (hν : 0 < ν) (hr : reset ∈ Ico 0 T)
    {width allotment testBound : ℝ} (hWidth : 0 < width) (hCharge : 0 < allotment) (hTest : 0 < testBound) :
    ∃ Λ ≥ (1 : ℝ), ∀ {q a childFloor childDetector childAbove : ℝ} {seed : Finset WaveVector},
    ∀ (child : RecurrentBlockBandExit hu reset q a width childFloor allotment childDetector testBound childAbove seed),
      Λ ≤ a → q < T → heatInputFloor root ≤ width * a / 8 →
      ∃ P ⊆ child.labels, P.Nonempty ∧
        let D := ownershipInputClusterModes P
        let level := child.frontier / 2
        ((∀ n ∈ D, frequencyMagnitude n < 8 * childFloor) ∧
          (level ≤ hu.ownershipInputClusterPower P reset ∨ ∃ t ∈ Ioo reset child.time,
            hu.ownershipInputClusterPower P t = level ∧ ∀ v ∈ Ico reset t, hu.ownershipInputClusterPower P v < level)) ∨
        (∀ n ∈ D, width * a < 8 * frequencyMagnitude n) ∧
          ∃ t : ℝ, let x : FloorTaylorEvent := (P, t)
            AffineStrictParentAtLevel hu reset child.time level x ∧
            x ∈ (ret.addSourceEvents {x}).admittedHeatEvents ∧
            ∀ active : Finset FloorTaylorEvent, x ∈ active → ∀ j ∈ P, ∀ n ∈ ownershipInputPacketModes j,
              ∀ k : ℤ, n ∈ periodicDyadicBandModes k →
                k ∈ (ret.addSourceEvents {x}).shells ∧ Sum.inr x ∈ (ret.addSourceEvents {x}).hull active k := by
  classical
  obtain ⟨Λ, hΛ, hLate⟩ := hu.exists_scale_highBandExit_after_prefix (B := width) (b := reset)
    hν hr hr.2 hWidth hCharge hTest
  refine ⟨Λ, hΛ, ?_⟩
  intro q a childFloor childDetector childAbove seed child hLarge hq hFloor
  have hq₀ := child.time_mem.2.trans hq
  obtain ⟨P, hP, hNonempty, _, hSide, hTime⟩ := hu.exists_oneSided_input_cluster_of_band_exit
    hr.1 child.time_mem.1 hq₀ child.frontier_pos (fun x hx => (child.records_first x hx).2.2.1) child.earlier_input
  refine ⟨P, hP, hNonempty, ?_⟩
  let D := ownershipInputClusterModes P
  let level := child.frontier / 2
  have hLevel : 0 < level := half_pos child.frontier_pos
  rcases hSide with hLow | hHigh
  · exact Or.inl ⟨fun n hn => by
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      exact hLow j hj n hnj, hTime⟩
  have hAbove (n : WaveVector) (hn : n ∈ D) : width * a < 8 * frequencyMagnitude n := by
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact hHigh j hj n hnj
  have hNoReset : ¬ level ≤ hu.ownershipInputClusterPower P reset := by
    intro hBad
    have hGrad := hBad.trans (hu.ownershipInputClusterPower_le_bandGradient hr P)
    exact (lt_irrefl reset) (hLate (child.time_mem.1.trans child.time_mem.2) hq hLarge le_rfl child.cutoff
      child.cutoff_bound child.frontier_eq D hAbove hGrad)
  obtain ⟨t, ht, hHit, hFirst⟩ := hTime.resolve_left hNoReset
  let x : FloorTaylorEvent := (P, t)
  let cutoff := max 1 (∑ k ∈ D, frequencyMagnitude k)
  have hCutoff : 1 ≤ cutoff := le_max_left _ _
  have hModes (n : WaveVector) (hn : n ∈ D) : frequencyMagnitude n ≤ 4 * cutoff := by
    have hSum := Finset.single_le_sum (f := frequencyMagnitude) (fun k _ => frequencyMagnitude_nonneg k) hn
    exact (hSum.trans (le_max_right 1 _)).trans (by linarith only [hCutoff])
  have htT := ht.2.trans hq₀
  obtain ⟨v, hv, hsol, hUnit, hReading, hPrior⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
    hr.1 ht.1.le htT hLevel (by positivity) P hModes hHit hFirst
  have hGrad := hHit.ge.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.1.trans ht.1.le, htT⟩ P)
  have hParent : AffineStrictParentAtLevel hu reset child.time level x :=
    ⟨hNonempty, ht, hLevel, hHit, hFirst, cutoff, hCutoff, hModes, hGrad, v, hv, hsol, hUnit, hReading, hPrior⟩
  have hAdmitFloor (n : WaveVector) (hn : n ∈ D) : heatInputFloor root ≤ frequencyMagnitude n :=
    hFloor.trans ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr ((hAbove n hn).trans_eq (mul_comm _ _))).le
  have hAdmit : x ∈ (ret.addSourceEvents {x}).admittedHeatEvents := by
    rcases ret.addSourceEvents_admitted_or_below {x} (Finset.mem_singleton_self x) with h | ⟨n, hn, hBelow⟩
    · exact h
    · exact (hBelow.not_ge (hAdmitFloor n hn)).elim
  refine Or.inr ⟨hAbove, t, hParent, hAdmit, ?_⟩
  intro active hactive j hj n hn k hk
  exact (ret.addSourceEvents {x}).heatEvent_band_has_trace hAdmit hactive hj hn
    (fun hZero => periodicDyadicBandModes_zero_notMem k (hZero ▸ hk)) hk

#print axioms exists_recurrentEntry_strict_highSide_in_addSourceEvents

/-- Seed modes belong to the full retest section and retain their base
    tags on every incident shell, for every active register. -/
theorem seedModes_section_and_hull_coverage
    {T ν reset s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    {original : RecurrentBlockBandExit hu reset s root B floor charge detector testConstant aboveTestConstant seeds}
    {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
    (ret : RegeneratedRetest regs basePoint) (O : Finset WaveVector) (hO : O ⊆ seeds) :
    O ⊆ ret.sectionModes ∧ ∀ active : Finset FloorTaylorEvent, ∀ n ∈ O, ∀ k : ℤ,
      n ∈ periodicDyadicBandModes k → k ∈ ret.shells ∧ Sum.inl n ∈ ret.hull active k := by
  classical
  refine ⟨?_, ?_⟩
  · intro n hn
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (original.seeds_in_section (hO hn))))
  · intro active n hn k hk
    have hseed := hO hn
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (original.seed_shells n hseed k hk)), ?_⟩
    have hBase : n ∈ ret.seedBase k := Finset.mem_filter.mpr ⟨hseed, hk⟩
    letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
    letI : DecidableEq FloorTaylorEvent := Classical.decEq _
    change Sum.inl n ∈ ((ret.seedBase k).map ⟨Sum.inl, Sum.inl_injective⟩) ∪ _
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨n, hBase, rfl⟩)

#print axioms seedModes_section_and_hull_coverage

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
