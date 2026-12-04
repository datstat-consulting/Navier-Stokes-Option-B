import PeriodicReceiverFlexibleAmplitudeDissipation
import PeriodicReceiverTerminalRetention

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
/-- Retain the terminal detector and take the first signed cell crossing on
    every expanded-hull state, with an energy and dissipation bound on its prefix. -/
theorem exists_receiverTerminal_dissipationCrossing_stage (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N : ℕ, ∃ σ > (0 : ℝ),
      ∀ extra : Register,
      let wide := (ret.addSourceEvents extra).widenReceiverTraces L hL
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        ∀ active ⊆ wide.events ∪ extra,
          let stage := wide.receiverSignedStage extra active A hA N (S active) (hS active)
          let run := stage.run (wide.zero_notMem_receiverSignedSection N) u r L
          (∀ i : CellLabel, terminal / 4 ≤ scale *
            (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskEnergy u s) ∧
          ∃ i ∈ periodicTransitionLabels L N, ∃ q ∈ Ioo r s, |run i q| = σ ∧
            (∀ j ∈ periodicTransitionLabels L N, ∀ t ∈ Ico r q, |run j t| < σ) ∧
            (∀ t ∈ Icc r q, ∀ j : CellLabel,
              (wide.receiverCellTestAt N extra active A hA (S active) (hS active) j).maskEnergy u t +
                ν * (wide.receiverCellTestAt N extra active A hA (S active) (hS active) j).maskDissipation u r t ≤
                (3 * terminal / 16) / scale) := by
  classical
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  obtain ⟨L, hL, N, A₀, hA₀, σ, hσ, henergy⟩ :=
    ret.exists_amplitudeFlexible_prefixEnergyDissipation_stage hν hu₀ hmean hr hs hterminal hreset m hm
  refine ⟨L, hL, N, σ, hσ, ?_⟩
  intro extra wide
  obtain ⟨Aseed, hAseed, hkeep⟩ := wide.exists_receiverCell_terminal_retention extra hr hs hterminal hseed
  let A := max A₀ Aseed
  have hA : 0 ≤ A := hA₀.trans (le_max_left _ _)
  obtain ⟨S, hS, hcap⟩ := henergy A (le_max_left _ _) hA extra
  refine ⟨A, hA, S, hS, ?_⟩
  intro active hactive stage run
  have hterminalRetained (i : CellLabel) : terminal / 4 ≤ scale *
      (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskEnergy u s :=
    hkeep A (le_max_right _ _) hA active hactive N (S active) (hS active) i
  refine ⟨hterminalRetained, ?_⟩
  have hbad : ∃ i ∈ periodicTransitionLabels L N, σ < |run i s| := by
    by_contra! hwithin
    let i : CellLabel := (false, 0, 0, 0)
    have hupper := hcap active s ⟨hrs.le, le_rfl⟩ hwithin i
    have hdiss : 0 ≤ ν *
        (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskDissipation u r s :=
      mul_nonneg hν.le ((wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskDissipation_nonneg u hrs.le)
    have hscaled := (le_div_iff₀ hscale).mp ((le_add_of_nonneg_right hdiss).trans hupper)
    have hlower := hterminalRetained i
    rw [mul_comm] at hscaled
    linarith only [hscaled, hlower, hterminal]
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hcont (i : CellLabel) : ContinuousOn (run i) (Icc r s) :=
    continuousOn_periodicTransitionCellRun hrs.le stage.shells _ _
      (continuousOn_periodicSolenoidalSectionSignal _ _ c hc)
      (continuousOn_periodicLerayLocalizedSectionSignal _ _ stage.mask stage.maskMeasurable stage.maskBound c hc)
      stage.core stage.exterior stage.coreMeasurable stage.exteriorMeasurable i
  obtain ⟨i, hi, q, hq, hhit, hfirst⟩ :=
    exists_first_registry_crossing_of_strict_terminal hrs.le (periodicTransitionLabels L N) run (fun _ => σ)
      (fun _ _ => hσ) (fun i _ => hcont i) (fun _ _ => intervalIntegral.integral_same) hbad
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
  intro t ht j
  apply hcap active t ⟨ht.1, ht.2.trans hq.2.le⟩ ?_ j
  intro k hk
  by_cases hbefore : t < q
  · exact (hfirst k hk t ⟨ht.1, hbefore⟩).le
  have heq : t = q := ht.2.antisymm (le_of_not_gt hbefore)
  subst t
  apply le_of_not_gt
  intro hlarge
  have hcont' := ((hcont k).mono (Icc_subset_Icc_right hq.2.le)).abs
  obtain ⟨a, ha, hahit, _⟩ := exists_first_crossing hq.1.le hcont'
    (hfirst k hk r ⟨le_rfl, hq.1⟩) hlarge.le
  have haq : a < q := ha.2.lt_of_ne (fun h => hlarge.ne' (h ▸ hahit))
  exact (hfirst k hk a ⟨ha.1.le, haq⟩).ne hahit

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
