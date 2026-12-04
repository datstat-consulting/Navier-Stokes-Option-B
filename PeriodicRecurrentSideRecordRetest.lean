import PeriodicReceiverSourceExpansion

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 3000000 in
/-- Admit the earlier side record with all its bands, then rebuild the
    signed queue on the expanded receiver section. The reset estimate and
    terminal seeds are those of the original block. -/
theorem exists_scaleThreshold_for_sideRecord_signed_retest
    {T ν r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : r ∈ Ico 0 T) {terminal : ℝ} (hterminal : 0 < terminal) (m : ℕ) (hm : 0 < m) :
    ∃ Λ ≥ (1 : ℝ),
      ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
        {seeds : Finset WaveVector}
        {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
        {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
        (ret : RegeneratedRetest regs basePoint),
        s < T → Λ ≤ scale → heatInputFloor scale / 4 ≤ floor →
        terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun y => u (y, s)) n →
        ∀ {active : Register}, active ⊆ ret.events → ∀ {x : FloorTaylorEvent},
          x ∈ ret.sideRecords → x ∉ active →
          x ∈ (ret.addSourceEvents ret.sideRecords).admittedHeatEvents → ∀ deficit > (0 : ℝ),
        let expanded := ret.addSourceEvents ret.sideRecords
        let D := ownershipInputClusterModes x.1
        ∃ L : ℝ, ∃ hL : expanded.width ≤ L, ∃ N : ℕ, ∃ A : ℝ, ∃ hA : 0 ≤ A,
        ∃ τ > (0 : ℝ), ∃ bound > (0 : ℝ), ∃ frontier > (0 : ℝ),
        ∃ labels : Finset OwnershipInputPacketIndex, ∃ records : Register,
          let wide := expanded.widenReceiverTraces L hL
          let E := wide.receiverSignedSection N
          let inputs := retainedRegistryInputModes N E
          let power (P : Finset OwnershipInputPacketIndex) := hu.ownershipInputClusterPower P r
          let sourceEvents := floorTaylorQueueEvents labels records r frontier power
          let receiver := wide.admittedReceiverEvents x.1 D {x}
          let more := wide.admittedReceiverEvents labels inputs sourceEvents
          let extra := receiver ∪ more
          x ∈ receiver ∧
          ∃ S : Register → Finset ℕ, ∃ hS : ∀ a, S a ⊆ Finset.range N,
          let cells := periodicTransitionLabels L N
          let run (a : Register) :=
            (wide.receiverSignedStage extra a A hA N (S a) (hS a)).run (wide.zero_notMem_receiverSignedSection N) u r L
          let start := insert x active
          ∃ history : List Register,
            let final := (start :: history).getLast (by simp)
            active.card < start.card ∧
            (start :: history).IsChain (fun a next =>
              ∃ i ∈ cells, ∃ q,
                (q ∈ Ioo r s ∧ |run a i q| = τ ∧ ∀ j ∈ cells, ∀ t ∈ Ico r q, |run a j t| < τ) ∧
                ∃ y ∈ more, y.1.Nonempty ∧
                  (∀ j ∈ y.1, j ∉ floorTaylorQueueMarks a ∧ (ownershipInputPacketModes j ∩ inputs).Nonempty) ∧
                  (y.2 = r ∨ y.2 ∈ Ioo r q) ∧ next = insert y a) ∧
            (∀ a ∈ start :: history, a ⊆ wide.events ∪ extra ∧ x ∈ a) ∧
            history.length ≤ (wide.events ∪ extra).card - start.card ∧
            wide.ReceiverMaskRetains x.1 D {x} more final A terminal deficit ∧
            ∃ i ∈ cells, ∃ q ∈ Ioo r s, |run final i q| = τ ∧
              (∀ j ∈ cells, ∀ t ∈ Ico r q, |run final j t| < τ) ∧
              (ν * (τ / 2) / bound ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
                EarlierUnadmittedInputEvent labels (bandAdmittedLabels labels wide.shells inputs) records
                  power inputs r frontier q ∧
                OneSidedInputVelocityTest labels u r q frontier floor (B * scale) (4 * periodicDyadicScale (N : ℤ))) := by
  classical
  obtain ⟨C, _, htail⟩ := exists_regeneratedHull_reset_tail (hu := hu) hr
  refine ⟨max 1 (C / (terminal / 8)), le_max_left _ _, ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint
    ret hs hlarge hfloor hseed active hactive x hx hfresh hadmit deficit hdeficit expanded D
  have hreset : scale * highVelocityEnergy (fun y => u (y, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8 := by
    refine (htail e.scale_ge_one hfloor).trans ((div_le_iff₀ (zero_lt_one.trans_le e.scale_ge_one)).mpr ?_)
    simpa only [mul_comm] using
      (div_le_iff₀ (div_pos hterminal (by norm_num))).mp ((le_max_right _ _).trans hlarge)
  have hfreq := (Finset.mem_filter.mp hadmit).2
  have hD : (0 : WaveVector) ∉ D := by
    intro hz
    have hpositive : 0 < heatInputFloor scale := by
      have hscale := zero_lt_one.trans_le e.scale_ge_one
      unfold heatInputFloor
      positivity
    exact hpositive.not_ge (by simpa [frequencyMagnitude] using hfreq 0 hz)
  obtain ⟨L, hL, N, A, hA, τ, hτ, bound, hbound, frontier, hfrontier, labels, records,
    S, hS, hstates, htrace⟩ := expanded.exists_augmentedReceiverStage x.1 D {x}
      hν hu₀ hmean hD hr.1 hs hterminal hdeficit hseed hreset m hm
  let wide := expanded.widenReceiverTraces L hL
  have hxReceiver : x ∈ wide.admittedReceiverEvents x.1 D {x} := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_singleton_self x, fun j hj => Finset.mem_filter.mpr ⟨hj, ?_⟩⟩
    intro n hn k hk
    have hnParts := Finset.mem_inter.mp hn
    exact (ret.addSourceEvents_band_has_trace ret.sideRecords hx hfreq (Finset.mem_singleton_self x)
      hj hnParts.2 (fun heq => hD (heq ▸ hnParts.1)) hk).1
  have hactiveWide : active ⊆ wide.events := hactive.trans (ret.events_subset_addSourceEvents ret.sideRecords)
  obtain ⟨history, hchain, hvalid, hlength, i, hi, q, hfirst, hresult⟩ := htrace active hactiveWide x hxReceiver
  have hfinal := (hvalid _ (List.getLast_mem (by simp))).1
  exact ⟨L, hL, N, A, hA, τ, hτ, bound, hbound, frontier, hfrontier, labels, records, hxReceiver, S, hS,
    history, Finset.card_lt_card (Finset.ssubset_insert hfresh), hchain, hvalid, hlength,
    (hstates _ hfinal).1, i, hi, q, hfirst.1, hfirst.2.1, hfirst.2.2, hresult⟩

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
