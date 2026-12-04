import PeriodicCoreSupportedCoverage
import PeriodicReceiverTerminalPaddedDissipation
import PeriodicRecurrentResetThreshold
import PeriodicFiniteRegistrySupremum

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
/-- One terminal receiver covers the internal, filter-defect, and mixed
    in-band channels at common crossing-scale constants. -/
theorem exists_recurrent_core_terminal_fiveChannel_source_history
    {ρ R frontier cap terminal θ : ℝ}
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hrreg : r ∈ Ico 0 T) (hρ : 0 < ρ) (hR : 0 < R) (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (hterminal : 0 < terminal) (hθ : 0 ≤ θ) (m : ℕ) (hm : 0 < m) :
    let κ := ν * ρ ^ 2
    let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
    let S := max 1 (Real.log (2 * cap / frontier) / κ)
    let d := ((frontier / 32) / 4) / (2 * ((2 * K) * Real.sqrt S))
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ s < T, ∀ scale ≥ Λ, ∀ O : Finset WaveVector,
    let M := scale ^ θ
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Register,
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ (B floor exitCharge detector testConstant aboveTestConstant b payment : ℝ)
      (seeds : Finset WaveVector)
      (exit : RecurrentBlockBandExit hu r s scale B floor exitCharge detector testConstant aboveTestConstant seeds)
      (regs : exit.RegeneratedInputRegistries b payment) (basePoint : Space),
      terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n →
      heatInputFloor scale / 4 ≤ floor →
    ∀ (ret : RegeneratedRetest regs basePoint) (allowance : ℝ), 0 < allowance →
    ∀ (chart : FloorTaylorChart r s scale⁻¹),
    ∃ L : ℝ, ∃ hL : (ret.addSourceEvents events).width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ), ∃ N : ℕ,
      N₀ ≤ N ∧ (ret.addSourceEvents events).taylorCutoff ≤ N ∧
    ∃ τ > (0 : ℝ), ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ τ N,
    ∃ split : FlexibleFloorWorkSplitRegistry queue,
    let wide := ((ret.addSourceEvents events).addSourceEvents split.expandedEvents).widenReceiverTraces L hL
    ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ shells : Register → Finset ℕ, ∃ hshells : ∀ active, shells active ⊆ Finset.range N,
    let cells := periodicTransitionLabels L N₀
    let hit (active : Register) (i : CellLabel) (q : ℝ) :=
      let run := (wide.receiverSignedStage split.expandedEvents active A hA N (shells active) (hshells active)).run
        (wide.zero_notMem_receiverSignedSection N) u r L
      |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
      (∀ t ∈ Icc r q, ∀ j : CellLabel,
        (wide.receiverCellTestAt N split.expandedEvents active A hA (shells active) (hshells active) j).maskEnergy u t +
          ν * (wide.receiverCellTestAt N split.expandedEvents active A hA (shells active) (hshells active) j).maskDissipation u r t ≤
            (3 * terminal / 16) / scale)
    ∀ initial ⊆ wide.events ∪ split.expandedEvents,
    ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
      split.DynamicWitnessedHistory wide chart A hA shells hshells cells hit (heatInputFloor scale)
        (fun _ q x => CoreChargedWindowParentWitness (reset := r) (scale := scale) (ρ := ρ)
          (d := d) (level := level) hu J events q x) initial final ∧
      (∀ i : CellLabel, terminal / 4 ≤ scale *
        (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) i).maskEnergy u s) ∧
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved (heatInputFloor scale) final x q) ∧
        CoreChargedWindowParentCoverage (reset := r) (scale := scale) (ρ := ρ) (d := d)
          (level := level) hu J events final q ∧
        CoreSupportedSourceCoverage (reset := r) (scale := scale) (ρ := ρ) (charge := (frontier / 32) / 4) (K := 2 * K) (S := S)
          (level := level) hu O J events final q := by
  intro κ K S d
  have hK : 0 < 2 * K := by dsimp only [K]; positivity
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨level, hlevel, Λ₀, hΛ₀, hsource⟩ :=
    exists_recurrent_core_supported_source_stage_history (hu := hu) hν hrreg hρ
      (show 0 < (frontier / 32) / 4 by positivity) hK hS
  let Λ := max Λ₀ (hu.recurrentResetThreshold hrreg terminal)
  have hΛ : 1 ≤ Λ := hΛ₀.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro s hs scale hscale O M
  have hscale₀ : Λ₀ ≤ scale := (le_max_left _ _).trans hscale
  have hroot : hu.recurrentResetThreshold hrreg terminal ≤ scale := (le_max_right _ _).trans hscale
  obtain ⟨J, events, hevents, hstage⟩ := hsource scale hscale₀ s hs O
  refine ⟨J, events, hevents, ?_⟩
  intro B floor exitCharge detector testConstant aboveTestConstant b payment seeds exit regs basePoint hseed hfloor
    ret allowance hallowance chart
  have hreset := hu.recurrent_reset_energy_of_large_root hrreg hterminal hroot hfloor
  let ret' := ret.addSourceEvents events
  obtain ⟨L, hL, N₀, σ, hσ, hcrossStage⟩ :=
    ret'.exists_receiverTerminal_paddedDissipation_stage hν hu₀ hmean hrreg.1 hs hterminal hseed hreset m hm
  have hM : 1 ≤ M := Real.one_le_rpow (hΛ.trans hscale) hθ
  obtain ⟨N, hN₀, hNold, hMN⟩ := ret'.exists_receiver_cutoff N₀ M
  let τ := finiteRegistryTolerance (periodicTransitionLabels L N) allowance
  have hτ : 0 < τ := finiteRegistryTolerance_pos _ hallowance
  have hrs := exit.time_mem.1.trans exit.time_mem.2
  have hscale' : 0 < scale := zero_lt_one.trans_le exit.scale_ge_one
  have hH : 0 < heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  obtain ⟨queue⟩ := exists_flexibleFloorWorkRegistries hu hν.le hrreg.1 hrs hs (zero_le_one.trans hM)
    (inv_nonneg.mpr hscale'.le) hτ N
  obtain ⟨split⟩ := queue.exists_splitRegistry hrreg.1 hs
  let wide := (ret'.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  obtain ⟨A, hA, shells, hshells, hcross⟩ := hcrossStage N hN₀ split.expandedEvents
  let cells := periodicTransitionLabels L N₀
  let hit (active : Register) (i : CellLabel) (q : ℝ) :=
    let run := (wide.receiverSignedStage split.expandedEvents active A hA N (shells active) (hshells active)).run
      (wide.zero_notMem_receiverSignedSection N) u r L
    |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
      (∀ t ∈ Icc r q, ∀ j : CellLabel,
        (wide.receiverCellTestAt N split.expandedEvents active A hA (shells active) (hshells active) j).maskEnergy u t +
          ν * (wide.receiverCellTestAt N split.expandedEvents active A hA (shells active) (hshells active) j).maskDissipation u r t ≤
            (3 * terminal / 16) / scale)
  have heventSource : events ⊆ wide.sourceEvents := by
    intro x hx
    change x ∈ (ret.sourceEvents ∪ events) ∪ split.expandedEvents
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hw : wide.addSourceEvents events = wide := by
    unfold addSourceEvents
    rw [Finset.union_eq_left.mpr heventSource]
  have hfind (active : Register) (hactive : active ⊆ wide.events ∪ split.expandedEvents) :
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q := (hcross active hactive).2
  refine ⟨L, hL, N₀, σ, hσ, N, hN₀, hNold, τ, hτ, queue, split, A, hA, shells, hshells, ?_⟩
  intro cells' hit' initial hinit
  have hstage' := hstage B floor exitCharge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
    wide N M scale⁻¹ τ (zero_lt_one.trans_le hM) queue split chart A hA shells hshells cells hit
      (heatInputFloor scale) hH hτ
  rw [hw] at hstage'
  obtain ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hgood, hcoverage⟩ :=
    hstage' hfind initial hinit
  refine ⟨final, hinitFinal, hfinal, hhistory, (hcross final hfinal).1, i, hi, q, hq, hhit, hwork, hside, hgood, ?_⟩
  exact hcoverage

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
