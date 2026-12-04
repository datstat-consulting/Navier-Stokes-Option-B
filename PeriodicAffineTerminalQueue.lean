import PeriodicAffineQueueSaturation
import PeriodicReceiverTerminalPaddedCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxHeartbeats 7000000 in
/-- Install the preassigned affine parents before the terminal receiver
    is built, then retest after each active above-floor parent insertion. -/
theorem exists_restarted_affineTerminalQueue (ret : RegeneratedRetest regs basePoint)
    {ι : Type*} {M τ E W a b δ terminal : ℝ}
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hM : 1 ≤ M) (hτ : 0 < τ) (hr : 0 ≤ r) (hs : s < T) (hδ : 0 < δ)
    (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) (scaleUnit : ℝˣ) (hunit : (scaleUnit : ℝ) = scale)
    (hcharts : ShortLowFrequencyCharts ν r s M E W scaleUnit u p basePoint)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hshort : (scaleUnit : ℝ) ^ 2 * (b - a) ≤ W)
    (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i))
    (lower upper : ι → ℝ) (hlower : ∀ i ∈ labels, 0 ≤ lower i)
    (hgap : ∀ i ∈ labels, lower i + δ < upper i - δ) :
    let clock := physicalTime scaleUnit a
    let duration := (scaleUnit : ℝ) ^ 2 * (b - a)
    ∃ chart : FloorTaylorChart r s scale⁻¹, chart.center r = basePoint ∧
    ∃ c : ℝ → Space, ∃ G : ℝ → Space ≃L[ℝ] Space,
      c = chart.center ∘ clock ∧ MapsTo clock (Icc 0 duration) (Icc a b) ∧
      G 0 = ContinuousLinearEquiv.refl ℝ Space ∧
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
        ((scaleUnit : ℝ)⁻¹ ^ 2) c G (Icc 0 duration) ∧
      ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧ ∃ records : Finset (ι × ℝ),
      ∃ events : Register, events.card ≤ records.card ∧
        (∀ z ∈ records, ∃ x ∈ events, AffineRecordedParent hu r a (clock z.2) M (upper z.1 - δ) modes x) ∧
        (∀ x ∈ events, ∃ z ∈ records, AffineRecordedParent hu r a (clock z.2) M (upper z.1 - δ) modes x) ∧
        ∃ L : ℝ, ∃ hL : (ret.addSourceEvents events).width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ), ∃ N : ℕ,
        N₀ ≤ N ∧ (ret.addSourceEvents events).taylorCutoff ≤ N ∧
        ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ τ N,
        ∃ split : FlexibleFloorWorkSplitRegistry queue,
          let wide := ((ret.addSourceEvents events).addSourceEvents split.expandedEvents).widenReceiverTraces L hL
          ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
          let cells := periodicTransitionLabels L N₀
          let hit (active : Register) (i : CellLabel) (q : ℝ) :=
            let run := (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
              (wide.zero_notMem_receiverSignedSection N) u r L
            |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
            (∀ t ∈ Icc r q, ∀ j : CellLabel,
              (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskEnergy u t ≤
                (3 * terminal / 16) / scale)
          (∀ x ∈ events, x ∈ wide.events ∨
            ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) ∧
          ∀ initial ⊆ (ret.addSourceEvents events).events,
            ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
              (∀ i : CellLabel, terminal / 4 ≤ scale *
                (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) i).maskEnergy u s) ∧
              ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
                (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
                  |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                    final part t| ≤ τ) ∧
                (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q →
                  split.SideResolved (heatInputFloor scale) final x q) ∧
                AffineParentCoverage hu (r := r) (origin := a) (M := M) (duration := duration)
                  (floor := heatInputFloor scale) (q := q) scaleUnit modes c G labels Ψ upper δ records events final := by
  classical
  intro clock duration
  have hscale : 0 < (scaleUnit : ℝ) := by rw [hunit]; exact zero_lt_one.trans_le e.scale_ge_one
  have hmean0 : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  obtain ⟨chart, hcenter, c, G, hc, hmap, hzero, hflow, modes, hmodes, records, events, hcard,
    hcover, hsource, haffine, _, _, _, _, _, hhull⟩ :=
    ret.exists_restarted_affineParentHull hν hmean0 hM hr hs hδ scaleUnit hscale hcharts ha hab hb hshort
      labels Ψ hΨ hΨc lower upper hlower hgap 0
  let ret' := ret.addSourceEvents events
  obtain ⟨L, hL, N₀, σ, hσ, hstage⟩ :=
    ret'.exists_receiverTerminal_paddedCrossing_stage hν hu₀ hmean hr hs hterminal hseed hreset m hm
  obtain ⟨N, hN₀, hNold, hMN⟩ := ret'.exists_receiver_cutoff N₀ M
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale' : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hH : 0 < heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  obtain ⟨queue⟩ := exists_flexibleFloorWorkRegistries hu hν.le hr hrs hs (zero_le_one.trans hM)
    (inv_nonneg.mpr hscale'.le) hτ N
  obtain ⟨split⟩ := queue.exists_splitRegistry hr hs
  let wide := (ret'.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  obtain ⟨A, hA, S, hS, hcross⟩ := hstage N hN₀ split.expandedEvents
  let cells := periodicTransitionLabels L N₀
  let hit (active : Register) (i : CellLabel) (q : ℝ) :=
    let run := (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
      (wide.zero_notMem_receiverSignedSection N) u r L
    |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
    (∀ t ∈ Icc r q, ∀ j : CellLabel,
      (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskEnergy u t ≤
        (3 * terminal / 16) / scale)
  have hfind (active : Register) (hactive : active ⊆ wide.events ∪ split.expandedEvents) :
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q := (hcross active hactive).2
  have hclass (x : FloorTaylorEvent) (hx : x ∈ events) : x ∈ wide.events ∨
      ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale := by
    rcases hhull.2.1 x hx with h | h
    · left
      have hx' : x ∈ ret'.events := Finset.mem_union_right _ h
      exact (ret'.events_subset_addSourceEvents split.expandedEvents) hx'
    · exact Or.inr h
  let hchart : FloorTaylorChart r s scale⁻¹ :=
    { center := chart.center
      centerContinuous := chart.centerContinuous
      cutoff := chart.cutoff
      cutoffContinuous := chart.cutoffContinuous
      cutoffCompact := chart.cutoffCompact
      cutoffBound := chart.cutoffBound
      cutoffRadius := by simpa only [hunit] using chart.cutoffRadius }
  refine ⟨hchart, hcenter, c, G, hc, hmap, hzero, hflow, modes, hmodes, records, events, hcard, hcover, hsource,
    L, hL, N₀, σ, hσ, N, hN₀, hNold, queue, split, A, hA, S, hS, hclass, ?_⟩
  intro initial hinit
  have hinit' : initial ⊆ wide.events ∪ split.expandedEvents :=
    (hinit.trans (ret'.events_subset_addSourceEvents split.expandedEvents)).trans Finset.subset_union_left
  obtain ⟨history, _, hvalid, _, tail, _, htailvalid, htailretained, i, hi, q, hq, hhit, hstable, hcoverage⟩ :=
    split.exists_affine_signed_saturation (ret := wide) hchart A hA S hS cells hit (heatInputFloor scale)
      hr hs hH (zero_lt_one.trans_le hM) hτ hfind scaleUnit modes c G labels Ψ lower upper hlower records events
      hclass haffine initial hinit'
  let before := (initial :: history).getLast (by simp)
  let final := (before :: tail).getLast (by simp)
  have hbefore := hvalid before (List.getLast_mem (by simp))
  have hfinal := htailvalid final (List.getLast_mem (by simp))
  have hretained : initial ⊆ final := hbefore.1.trans (htailretained before (by
    change before ∈ before :: tail
    exact List.mem_cons_self))
  exact ⟨final, hretained, hfinal.2, (hcross final hfinal.2).1, i, hi, q, hq, hhit, hstable.1, hstable.2, hcoverage⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
