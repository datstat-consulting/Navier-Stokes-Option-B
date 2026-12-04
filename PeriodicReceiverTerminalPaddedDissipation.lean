import PeriodicReceiverTerminalDissipationCrossing
import PeriodicReceiverSectionPadding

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

set_option maxHeartbeats 5000000 in
/-- The terminal detector and its first signed crossing persist when the
    receiver section is padded, including its masked dissipation bound. -/
theorem exists_receiverTerminal_paddedDissipation_stage (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ),
      ∀ (N : ℕ), N₀ ≤ N → ∀ extra : Register,
      let wide := (ret.addSourceEvents extra).widenReceiverTraces L hL
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        ∀ active ⊆ wide.events ∪ extra,
          let stage := wide.receiverSignedStage extra active A hA N (S active) (hS active)
          let run := stage.run (wide.zero_notMem_receiverSignedSection N) u r L
          (∀ i : CellLabel, terminal / 4 ≤ scale *
            (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskEnergy u s) ∧
          ∃ i ∈ periodicTransitionLabels L N₀, ∃ q ∈ Ioo r s, |run i q| = σ ∧
            (∀ j ∈ periodicTransitionLabels L N₀, ∀ t ∈ Ico r q, |run j t| < σ) ∧
            (∀ t ∈ Icc r q, ∀ j : CellLabel,
              (wide.receiverCellTestAt N extra active A hA (S active) (hS active) j).maskEnergy u t +
                ν * (wide.receiverCellTestAt N extra active A hA (S active) (hS active) j).maskDissipation u r t ≤
                (3 * terminal / 16) / scale) := by
  classical
  obtain ⟨L, hL, N₀, σ, hσ, hstage⟩ :=
    ret.exists_receiverTerminal_dissipationCrossing_stage hν hu₀ hmean hr hs hterminal hseed hreset m hm
  refine ⟨L, hL, N₀, σ, hσ, ?_⟩
  intro N hN extra wide
  obtain ⟨A, hA, S, hS, hcross⟩ := hstage extra
  have hS' (active : Register) : S active ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.mpr ((Finset.mem_range.mp (hS active hk)).trans_le hN)
  refine ⟨A, hA, S, hS', ?_⟩
  intro active hactive stage run
  obtain ⟨hterminal, i, hi, q, hq, hhit, hfirst, hprefix⟩ := hcross active hactive
  have hrun (j : CellLabel) (t : ℝ) : run j t =
      (wide.receiverSignedStage extra active A hA N₀ (S active) (hS active)).run
        (wide.zero_notMem_receiverSignedSection N₀) u r L j t := by
    calc
      _ = (wide.receiverCellTestAt N extra active A hA (S active) (hS' active) j).runningWork u r t :=
        (wide.receiverCellTestAt_runningWork N extra active A hA (S active) (hS' active) j t).symm
      _ = (wide.receiverCellTestAt N₀ extra active A hA (S active) (hS active) j).runningWork u r t :=
        wide.receiverCellTestAt_runningWork_pad hN extra active A hA (S active) (hS active) (hS' active) j t
      _ = _ := wide.receiverCellTestAt_runningWork N₀ extra active A hA (S active) (hS active) j t
  have hpad (j : CellLabel) (t : ℝ) :
      (wide.receiverCellTestAt N extra active A hA (S active) (hS' active) j).maskEnergy u t =
        (wide.receiverCellTestAt N₀ extra active A hA (S active) (hS active) j).maskEnergy u t :=
    wide.receiverCellTestAt_maskEnergy_pad hN extra active A hA (S active) (hS active) (hS' active) j t
  have hdissPad (j : CellLabel) (t : ℝ) :
      (wide.receiverCellTestAt N extra active A hA (S active) (hS' active) j).maskDissipation u r t =
        (wide.receiverCellTestAt N₀ extra active A hA (S active) (hS active) j).maskDissipation u r t := by
    let test := wide.receiverCellTestAt N₀ extra active A hA (S active) (hS active) j
    exact test.maskDissipation_pad (wide.receiverSignedSection_mono hN)
      (wide.zero_notMem_receiverSignedSection N) u r t
  refine ⟨?_, i, hi, q, hq, ?_, ?_, ?_⟩
  · intro j
    rw [hpad]
    exact hterminal j
  · simpa only [hrun] using hhit
  · intro j hj t ht
    simpa only [hrun] using hfirst j hj t ht
  · intro t ht j
    rw [hpad, hdissPad]
    exact hprefix t ht j

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
