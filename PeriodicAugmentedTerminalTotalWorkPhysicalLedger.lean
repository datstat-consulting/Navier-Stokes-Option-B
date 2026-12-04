import PeriodicAugmentedTerminalTotalWorkQueue
import PeriodicReceiverPaddedTotalWorkPayment
import PeriodicReceiverPaddedLowWorkInputRecord

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 9500000 in
/-- At the final crossing of the actual finite queue, either add the fixed
    physical payment to the ledger or retain the same-mask low-input test
    and its original earlier crossing in a preselected source registry. -/
theorem exists_augmentedTerminal_totalWorkQueue_physicalLedger
    {T ν payment terminal : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hpayment : 0 < payment) (hterminal : 0 < terminal) :
    ∃ physical > (0 : ℝ), ∀ {r}, r ∈ Ico 0 T → ∃ Λ ≥ (1 : ℝ),
    ∀ {s scale B floor charge detector testConstant aboveTestConstant b τ : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (m : ℕ),
      0 < m → s < T → Λ ≤ scale → heatInputFloor scale / 4 ≤ floor → 0 < τ →
      terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n →
      scale * highVelocityEnergy (fun x => u (x, r)) (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8 →
      let M := min floor (heatInputFloor scale / 4) / 2
      ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ N : ℕ,
      ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ τ N,
      ∃ split : FlexibleFloorWorkSplitRegistry queue,
        let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
        let cells := periodicTransitionLabels L N₀
        ∃ frontier > (0 : ℝ), ∃ pairs : Finset OwnershipSpatialSourceIndex, ∃ records : Register,
        let U := ownershipRegistryInputLabels pairs
        records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        ∃ root cut : ℕ, root ≤ cut ∧ scale ≤ (2 : ℝ) ^ root ∧ (2 : ℝ) ^ root ≤ 2 * scale ∧
          scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut ∧ (2 : ℝ) ^ cut ≤ 2 * (scale * Real.sqrt scale) ∧
        let test (active : Register) := wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active)
        let st (active : Register) := wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)
        let hit (active : Register) (_ : CellLabel) (q : ℝ) :=
          let run := (st active).run (wide.zero_notMem_receiverSignedSection N) u r L
          let total (t : ℝ) := scale * ∑ i ∈ cells, |run i t|
          total q = terminal / 64 ∧ (∀ t ∈ Ico r q, total t < terminal / 64) ∧
          ∀ t ∈ Icc r q, ∀ i, (test active i).maskEnergy u t + ν * (test active i).maskDissipation u r t ≤
            (3 * terminal / 16) / scale
        ∀ (chart : FloorTaylorChart r s scale⁻¹) (initial : Register), initial ⊆ ret.events →
          ∃ history : List Register,
            let final := (initial :: history).getLast (by simp)
            (initial :: history).IsChain (split.SignedInserts wide chart A hA S hS cells hit (heatInputFloor scale)) ∧
            (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ wide.events ∪ split.expandedEvents) ∧
            history.length ≤ (wide.events ∪ split.expandedEvents).card - initial.card ∧
            (∀ i, terminal / 4 ≤ scale * (test final i).maskEnergy u s) ∧
            ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
              (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
                |queue.work chart (test final j) final part t| ≤ τ) ∧
              (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved (heatInputFloor scale) final x q) ∧
              ((∀ ledgerEnd ≤ r, RootReceiverPhysicalPayment T ν u ledgerEnd q physical) ∨
                ∃ G : PeriodicRetainedTransitionTest wide.shells N (wide.receiverSignedSection N) L,
                  G.shells = (st final).shells ∧ G.mask = (st final).mask ∧
                  G.core = (st final).core ∧ G.exterior = (st final).exterior ∧
                  (∀ j k l z, G.selector j k l z ≠ 0 → max j k ≤ periodicInputCutoffAtOutput root cut l + 2) ∧
                  terminal / 256 ≤ scale * G.runningWork u r q ∧
                  ∃ P ⊆ U, P.Nonempty ∧
                    (∀ j ∈ P, (ownershipInputPacketModes j ∩ retainedRegistryInputModes N (wide.receiverSignedSection N)).Nonempty) ∧
                    ∃ a ∈ Ico r q,
                      ((a = r ∧ frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, a) ∈ records) ∧
                        HeatInputVelocityParent u r a (4 * periodicDyadicScale (N : ℤ)) frontier P) := by
  classical
  obtain ⟨physical, hphysical, hpaymentOrLow⟩ := exists_widened_totalWork_payment_or_lowWork hu hν hterminal
  refine ⟨physical, hphysical, ?_⟩
  intro r hr
  obtain ⟨Λ, hΛ, hqueue⟩ :=
    exists_augmentedTerminal_totalWorkQueue hu hν hu₀ hmean hr.1 le_rfl hr.2 hpayment hterminal
  refine ⟨Λ, hΛ, ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b τ seeds e regs basePoint
    ret m hm hs hscale hfloor hτ hseed hreset M
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale₀ := zero_lt_one.trans_le e.scale_ge_one
  obtain ⟨L, hL, N₀, N, queue, split, _, _, A, hA, S, hS, hstage⟩ :=
    hqueue ret m hm hs hscale hfloor hτ hseed hreset
  let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  obtain ⟨frontier, hf, pairs, records, hcard, hrecords, hsource⟩ :=
    hu.exists_paddedLowWork_velocityInputRegistry hν.le hr.1 hrs hs hscale₀ hterminal N
  obtain ⟨root, cut, hroot, hrootLower, hrootUpper, hcutLower, hcutUpper, hclass⟩ :=
    hpaymentOrLow wide N₀ N hr.1 hs
  refine ⟨L, hL, N₀, N, queue, split, frontier, hf, pairs, records, hcard, hrecords,
    A, hA, S, hS, root, cut, hroot, hrootLower, hrootUpper, hcutLower, hcutUpper, ?_⟩
  intro test st hit chart initial hinit
  obtain ⟨history, hchain, hvalid, hlength, hretain, i, hi, q, hq, hhit, hwork, hside, _⟩ :=
    hstage chart initial hinit
  refine ⟨history, hchain, hvalid, hlength, hretain, i, hi, q, hq, hhit, hwork, hside, ?_⟩
  let final := (initial :: history).getLast (by simp)
  have hresult := hclass split.expandedEvents final A hA (S final) (hS final) q hq hhit.1 hhit.2.2
  rcases hresult with hpay | ⟨G, hS', hmask, hcore, hexterior, hcutoff, hcharge⟩
  · exact Or.inl hpay
  · refine Or.inr ⟨G, hS', hmask, hcore, hexterior, ?_, hcharge, hsource G ⟨hq.1, hq.2.le⟩ hcharge⟩
    intro j k l z hz
    exact hcutoff j k l z hz

#print axioms exists_augmentedTerminal_totalWorkQueue_physicalLedger

/-- A regular restart can lie past the current physical ledger and leave
    less dissipation than the fixed payment on every remaining prefix. -/
theorem RootReceiverPhysicalPayment.exists_strict_ledger_reset
    {T ν ledgerEnd physical : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hledger : ledgerEnd ∈ Ico 0 T)
    (hphysical : 0 < physical) :
    ∃ r ∈ Ico 0 T, ledgerEnd < r ∧ ∀ q < T, ¬ RootReceiverPhysicalPayment T ν u r q physical := by
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν 0
  obtain ⟨r₀, hr₀, htail⟩ := exists_reset_dissipation_lt hu hν (hledger.1.trans_lt hledger.2) hphysical 0
  let mid := (ledgerEnd + T) / 2
  have hmid : ledgerEnd < mid := by dsimp only [mid]; linarith only [hledger.2]
  have hmidT : mid < T := by dsimp only [mid]; linarith only [hledger.2]
  let r := max mid r₀
  refine ⟨r, ⟨hr₀.1.trans (le_max_right _ _), max_lt hmidT hr₀.2⟩, hmid.trans_le (le_max_left _ _), ?_⟩
  intro q hq hpay
  have hsub : Ioc r q ⊆ Ioo r₀ T := fun _ hz =>
    ⟨(le_max_right mid r₀).trans_lt hz.1, hz.2.trans_lt hq⟩
  have hsmall := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail
  exact hsmall.not_ge (hpay.le_prefix hu hν)

#print axioms RootReceiverPhysicalPayment.exists_strict_ledger_reset

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
