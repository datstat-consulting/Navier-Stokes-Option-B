import PeriodicHighOutputTerminalReceiver
import PeriodicCoreUnifiedRegistryBudget
import PeriodicCoreFloorThreshold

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
/-- Fixed crossing constants determine a common source-test budget and a
    sufficiently large root threshold before the terminal receiver registry
    and dynamic history are selected. The derivative budget `M₀` is assumed
    to hold uniformly for the crossing tests. -/
theorem exists_recurrent_highOutput_fixedStage_terminal_history
    {terminal θ ρ R M₀ S frontier : ℝ}
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hrreg : r ∈ Ico 0 T) (hterminal : 0 < terminal) (hθ : 0 ≤ θ)
    (hρ : 0 < ρ) (hR : 0 < R) (hS : 0 < S) (hfrontier : 0 < frontier)
    (m : ℕ) (hm : 0 < m) :
    let charge := (frontier / 32) / 4
    let bound := periodicCoreUnifiedRegistryBudget ν ρ R M₀ S
    let d := charge / (4 * bound)
    0 < charge ∧ 0 < bound ∧
      360 * R * S ≤ bound ^ 2 ∧
      (360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M₀ + 2 * (ν * R ^ 2)) ^ 2 * S ≤ bound ^ 2 ∧
      (2 * Real.sqrt ((R / ρ) ^ 4 * (360 * R))) * Real.sqrt S ≤ bound ∧
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ s < T, ∀ scale ≥ Λ,
    heatInputFloor scale ≤ ρ * scale / 16 ∧
    let M := scale ^ θ
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Register,
      UnrestrictedPhysicalL2SourceCoverage hu s charge bound J ∧
      SupportedPhysicalL2SourceCoverage hu s charge bound J ∧
      HighOutputPhysicalL2SourceCoverage hu s charge bound J ∧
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
        (fun _ q x => RegisteredWindowParentWitness (reset := r) (rootScale := scale)
          (d := d / Real.sqrt 2) (level := level) hu J events q x) initial final ∧
      (∀ i : CellLabel, terminal / 4 ≤ scale *
        (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) i).maskEnergy u s) ∧
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved (heatInputFloor scale) final x q) ∧
        RegisteredHighWindowResolution (reset := r) (scale := scale) (d := d / Real.sqrt 2)
          (level := level) hu J events final q := by
  intro charge bound d
  have hcharge : 0 < charge := by dsimp only [charge]; positivity
  obtain ⟨hbound, hexterior, hlinear, hcore⟩ :=
    periodicCoreUnifiedRegistryBudget_bounds (ν := ν) (ρ := ρ) (M := M₀) hR.le hS.le
  refine ⟨hcharge, hbound, hexterior, hlinear, hcore, ?_⟩
  obtain ⟨level, hlevel, Λ₁, hΛ₁, hreceiver⟩ :=
    exists_recurrent_highOutput_terminal_source_history (hu := hu) hν hu₀ hmean hrreg hcharge hbound hterminal hθ m hm
  obtain ⟨Λ₂, hΛ₂, hfloor⟩ := exists_core_above_heatInputFloor hρ
  let Λ := max Λ₁ Λ₂
  have hΛ : 1 ≤ Λ := hΛ₁.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro s hs scale hscale
  exact ⟨hfloor scale ((le_max_right _ _).trans hscale),
    hreceiver s hs scale ((le_max_left _ _).trans hscale)⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
