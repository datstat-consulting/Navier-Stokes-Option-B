import PeriodicReceiverTotalWorkEnergy

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxHeartbeats 7500000 in
/-- The retained terminal detector forces a first crossing of the total
    signed work. Padding the receiver section preserves that crossing and
    its localized energy and dissipation bound. -/
theorem exists_receiverTerminal_paddedTotalWorkCrossing_stage (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ : ℕ,
      ∀ (N : ℕ), N₀ ≤ N → ∀ extra : Register,
      let wide := (ret.addSourceEvents extra).widenReceiverTraces L hL
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        ∀ active ⊆ wide.events ∪ extra,
          let run := (wide.receiverSignedStage extra active A hA N (S active) (hS active)).run
            (wide.zero_notMem_receiverSignedSection N) u r L
          let total (t : ℝ) := scale * (∑ i ∈ periodicTransitionLabels L N₀, |run i t|)
          (∀ i : CellLabel, terminal / 4 ≤ scale *
            (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskEnergy u s) ∧
          ∃ q ∈ Ioo r s, total q = terminal / 64 ∧
            (∀ t ∈ Ico r q, total t < terminal / 64) ∧
            (∀ t ∈ Icc r q, ∀ j : CellLabel,
              (wide.receiverCellTestAt N extra active A hA (S active) (hS active) j).maskEnergy u t +
                ν * (wide.receiverCellTestAt N extra active A hA (S active) (hS active) j).maskDissipation u r t ≤
                  (3 * terminal / 16) / scale) := by
  classical
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  obtain ⟨L, hL, N₀, A₀, hA₀, henergy⟩ :=
    ret.exists_amplitudeFlexible_totalWorkDissipation_stage hν hu₀ hmean hr hs hterminal hreset m hm
  refine ⟨L, hL, N₀, ?_⟩
  intro N hN extra wide
  obtain ⟨Aseed, hAseed, hkeep⟩ := wide.exists_receiverCell_terminal_retention extra hr hs hterminal hseed
  let A := max A₀ Aseed
  have hA : 0 ≤ A := hA₀.trans (le_max_left _ _)
  obtain ⟨S, hS₀, hcap⟩ := henergy A (le_max_left _ _) hA extra
  have hS : ∀ active, S active ⊆ Finset.range N := fun active _ hk =>
    Finset.mem_range.mpr ((Finset.mem_range.mp (hS₀ active hk)).trans_le hN)
  refine ⟨A, hA, S, hS, ?_⟩
  intro active hactive run total
  let stage₀ := wide.receiverSignedStage extra active A hA N₀ (S active) (hS₀ active)
  let run₀ := stage₀.run (wide.zero_notMem_receiverSignedSection N₀) u r L
  let total₀ (t : ℝ) := scale * (∑ i ∈ periodicTransitionLabels L N₀, |run₀ i t|)
  have hrun (j : CellLabel) (t : ℝ) : run j t = run₀ j t := calc
    _ = (wide.receiverCellTestAt N extra active A hA (S active) (hS active) j).runningWork u r t :=
      (wide.receiverCellTestAt_runningWork N extra active A hA (S active) (hS active) j t).symm
    _ = (wide.receiverCellTestAt N₀ extra active A hA (S active) (hS₀ active) j).runningWork u r t :=
      wide.receiverCellTestAt_runningWork_pad hN extra active A hA (S active) (hS₀ active) (hS active) j t
    _ = _ := wide.receiverCellTestAt_runningWork N₀ extra active A hA (S active) (hS₀ active) j t
  have htotal (t : ℝ) : total t = total₀ t := by simp only [total, total₀, hrun]
  have hpad (j : CellLabel) (t : ℝ) :
      (wide.receiverCellTestAt N extra active A hA (S active) (hS active) j).maskEnergy u t =
        (wide.receiverCellTestAt N₀ extra active A hA (S active) (hS₀ active) j).maskEnergy u t :=
    wide.receiverCellTestAt_maskEnergy_pad hN extra active A hA (S active) (hS₀ active) (hS active) j t
  have hdissPad (j : CellLabel) (t : ℝ) :
      (wide.receiverCellTestAt N extra active A hA (S active) (hS active) j).maskDissipation u r t =
        (wide.receiverCellTestAt N₀ extra active A hA (S active) (hS₀ active) j).maskDissipation u r t :=
    (wide.receiverCellTestAt N₀ extra active A hA (S active) (hS₀ active) j).maskDissipation_pad
      (wide.receiverSignedSection_mono hN) (wide.zero_notMem_receiverSignedSection N) u r t
  have hterminal₀ (i : CellLabel) : terminal / 4 ≤ scale *
      (wide.receiverCellTestAt N₀ extra active A hA (S active) (hS₀ active) i).maskEnergy u s :=
    hkeep A (le_max_right _ _) hA active hactive N₀ (S active) (hS₀ active) i
  refine ⟨fun i => (hpad i s).symm ▸ hterminal₀ i, ?_⟩
  have hbad : terminal / 64 < total₀ s := by
    by_contra! hwithin
    let i : CellLabel := (false, 0, 0, 0)
    have hupper := hcap active s ⟨hrs.le, le_rfl⟩ hwithin i
    have hdiss : 0 ≤ ν *
        (wide.receiverCellTestAt N₀ extra active A hA (S active) (hS₀ active) i).maskDissipation u r s :=
      mul_nonneg hν.le
        ((wide.receiverCellTestAt N₀ extra active A hA (S active) (hS₀ active) i).maskDissipation_nonneg u hrs.le)
    have hscaled := (le_div_iff₀ hscale).mp ((le_add_of_nonneg_right hdiss).trans hupper)
    have hlower := hterminal₀ i
    rw [mul_comm] at hscaled
    linarith only [hscaled, hlower, hterminal]
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hcont (i : CellLabel) : ContinuousOn (run₀ i) (Icc r s) :=
    continuousOn_periodicTransitionCellRun hrs.le stage₀.shells _ _
      (continuousOn_periodicSolenoidalSectionSignal _ _ c hc)
      (continuousOn_periodicLerayLocalizedSectionSignal _ _ stage₀.mask stage₀.maskMeasurable stage₀.maskBound c hc)
      stage₀.core stage₀.exterior stage₀.coreMeasurable stage₀.exteriorMeasurable i
  have hcontinuous : ContinuousOn total₀ (Icc r s) :=
    continuousOn_const.mul (continuousOn_finset_sum _ fun i _ => (hcont i).abs)
  have hstart : total₀ r < terminal / 64 := by
    have hzero (i : CellLabel) : run₀ i r = 0 := intervalIntegral.integral_same
    simp only [total₀, hzero, abs_zero, Finset.sum_const_zero, mul_zero]
    positivity
  obtain ⟨q, hq, hhit, hfirst⟩ := exists_first_crossing hrs.le hcontinuous hstart hbad.le
  have hqs : q < s := hq.2.lt_of_ne (fun heq => hbad.ne (heq ▸ hhit).symm)
  refine ⟨q, ⟨hq.1, hqs⟩, (htotal q).trans hhit, fun t ht => (htotal t).trans_lt (hfirst t ht), ?_⟩
  intro t ht j
  have hwithin : total₀ t ≤ terminal / 64 := by
    rcases ht.2.eq_or_lt with hEq | hlt
    · exact hEq.symm ▸ hhit.le
    · exact (hfirst t ⟨ht.1, hlt⟩).le
  rw [hpad, hdissPad]
  exact hcap active t ⟨ht.1, ht.2.trans hqs.le⟩ hwithin j

#print axioms exists_receiverTerminal_paddedTotalWorkCrossing_stage

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
