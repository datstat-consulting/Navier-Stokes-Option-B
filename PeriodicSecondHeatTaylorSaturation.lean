import PeriodicRecurrentRegeneratedRetest
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace NavierStokes
private theorem secondHeat_cutoff_range {scale : ℝ} (hscale : (64 : ℝ) ^ 2 ≤ scale) :
    1 ≤ 4 * RecurrentBlockBandExit.heatInputFloor scale ∧
      4 * RecurrentBlockBandExit.heatInputFloor scale ≤ scale ^ (5 / 9 : ℝ) := by
  have hscale₁ : 1 ≤ scale := (by norm_num : (1 : ℝ) ≤ 64 ^ 2).trans hscale
  have hsqrt : 64 ≤ Real.sqrt scale := by
    have h := Real.sqrt_le_sqrt hscale
    norm_num at h ⊢
    exact h
  have hpow : Real.sqrt scale ≤ scale ^ (5 / 9 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hscale₁ (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt scale := Real.sqrt_nonneg _
  constructor <;> dsimp only [RecurrentBlockBandExit.heatInputFloor] <;> linarith


set_option maxHeartbeats 1000000 in
/-- The low field used by the second heat parent has a finite Taylor-work
    saturation at its exact cutoff, together with the physical core bounds. -/
theorem SolvesOn.exists_secondHeat_floorWork_saturation
    {T ν r terminal coreRadius ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : r ∈ Ico 0 T)
    (hterminal : 0 < terminal) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint)
      (S : (Finset FloorTaylorEvent) → Finset ℕ) (hS : ∀ a, S a ⊆ Finset.range ret.cutoff),
      s < T → Λ ≤ scale → ret.PrefixReceiverBound S hS terminal →
      ∀ {active : (Finset FloorTaylorEvent)} {i : Bool × (WaveVector × WaveVector × WaveVector)} {q : ℝ},
      i ∈ ret.cells → ret.FirstCrossing S hS active i q →
      ∀ chart : FloorTaylorChart r s scale⁻¹,
        LowFrequencyTaylorBounds u T (4 * RecurrentBlockBandExit.heatInputFloor scale) scale coreRadius ε ∧
        ∃ τ > (0 : ℝ), ∃ queue : ret.FloorWorkRegistries (4 * RecurrentBlockBandExit.heatInputFloor scale) scale⁻¹ τ,
        ∃ history : List (Finset FloorTaylorEvent),
          let final := (active :: history).getLast (by simp)
          let test := ret.cellTest active (S active) (hS active) i
          (active :: history).IsChain (queue.Inserts chart S hS active q) ∧
          (∀ marked ∈ active :: history, marked ⊆ active ∪ queue.events) ∧
          history.length ≤ (active ∪ queue.events).card - active.card ∧
          (∀ j ∈ ret.cells, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
            |queue.work chart (ret.cellTest active (S active) (hS active) j) final part t| ≤ τ) ∧
          scale * (ν * |test.floorLowLowWork hu (4 * RecurrentBlockBandExit.heatInputFloor scale) r q -
            test.floorLowLowMarkedWork hu (4 * RecurrentBlockBandExit.heatInputFloor scale) queue.chart.packets
              (floorTaylorQueueMarks final) r q|) ≤ ε := by
  obtain ⟨L, _, hqueue⟩ :=
    RecurrentBlockBandExit.RegeneratedRetest.exists_scaleThreshold_for_cell_floorLowLow_debit hu hν hr.1 hterminal hε
  obtain ⟨L', _, hTaylor⟩ := hu.exists_secondHeat_lowFrequencyTaylorBounds hν.le hr (radius := coreRadius) hε
  refine ⟨max ((64 : ℝ) ^ 2) (max L L'), (by norm_num : (1 : ℝ) ≤ 64 ^ 2).trans (le_max_left _ _), ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint ret S hS hs hscale hcap active i q hi hfirst chart
  have hrange := secondHeat_cutoff_range ((le_max_left _ _).trans hscale)
  have hL : L ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hscale)
  have hL' : L' ≤ scale := (le_max_right _ _).trans ((le_max_right _ _).trans hscale)
  exact ⟨hTaylor scale hL', hqueue hs hL hrange.1 hrange.2 hcap hi hfirst chart⟩



end NavierStokes
