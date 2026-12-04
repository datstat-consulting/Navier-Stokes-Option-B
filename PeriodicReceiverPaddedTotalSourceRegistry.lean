import PeriodicRecurrentStaticSourceClassification
import PeriodicRecurrentWidenedFloorAllowance
import PeriodicFiniteRegistryAllowance

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 5100000 in
/-- A total signed crossing of the widened section forces either an earlier
    physical floor-receiver hit or a charged high or transport cell. The
    full two-low work is debited against one total allowance on that prefix. -/
theorem exists_widened_totalSource_classification
    {T ν r ledger payment terminal : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hrLedger : r ≤ ledger) (hledger : ledger < T)
    (hpayment : 0 < payment) (hterminal : 0 < terminal) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (N : ℕ) (cells : Finset CellLabel),
      s < T → Λ ≤ scale → heatInputFloor scale / 4 ≤ floor →
      let M := min floor (heatInputFloor scale / 4) / 2
      let η := (M ^ 6)⁻¹
      let τ := finiteRegistryTolerance cells (terminal / (128 * scale))
      ∃ high : RetainedAboveFloorRegistry hu r s M τ N,
        ∃ transport : RetainedFloorTransportRegistry hu r s τ N,
        ∀ (extra active : Register) {A : ℝ} (hA : 0 ≤ A) (S : Finset ℕ) (hS : S ⊆ Finset.range N) {q : ℝ},
          let test := ret.receiverCellTestAt N extra active A hA S hS
          let run := (ret.receiverSignedStage extra active A hA N S hS).run
            (ret.zero_notMem_receiverSignedSection N) u r ret.width
          q ∈ Ioo r s → scale * (∑ i ∈ cells, |run i q|) = terminal / 64 →
          ((∀ t ∈ Icc r q, periodicFloorReceiverEnergy M u t ≤ η ^ 2) ∧
            ∃ i ∈ cells,
              (test i).AboveFloorCrossing hu M r q τ high.bound high.frontier high.input_gap high.packets high.records ∨
                (test i).FloorTransportCrossing hu M r q τ transport.bound transport.gap transport.frontier
                  transport.packets transport.records) ∨
          ∃ t ∈ Ioo ledger q, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
            (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧
            let a := ownershipHeatWindowStart ν 1 (Real.sqrt M * η) (Real.sqrt M * η) M r t
            ledger < a ∧ hu.HasFloorReceiverHeatPackets M η r t ∧
              (payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨
                hu.HasFloorReceiverQueueParent M η r t payment ret.shells) := by
  classical
  obtain ⟨C, hC, hsum⟩ := exists_sum_abs_widenedCell_floorLowLowWork_bound
  obtain ⟨_, _, Λ₀, hΛ₀, hcapOrHit⟩ := hu.exists_resetFloor_static_marked_debit_or_heat
    hν hmean hr hrLedger hledger hpayment
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  let budget := (μ (Ioo r T)).toReal
  let coefficient := C * (2048 : ℝ) ^ (5 / 2 : ℝ) * budget
  have hlim : Tendsto (fun x : ℝ => coefficient * x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul coefficient
  have hsmall := (tendsto_order.mp hlim).2 _ (mul_pos hν (div_pos hterminal (by norm_num : (0 : ℝ) < 128)))
  obtain ⟨Λ₁, hΛ₁⟩ := eventually_atTop.mp hsmall
  let Λ := max (max Λ₀ Λ₁) ((2048 : ℝ) ^ 2)
  refine ⟨Λ, hΛ₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b seeds e regs basePoint
    ret N cells hs hΛ hfloor M η τ
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  have hMscale : M = Real.sqrt scale / 2048 := by
    dsimp only [M]
    rw [min_eq_right hfloor]
    unfold heatInputFloor
    ring
  have hM : 1 ≤ M := by
    rw [hMscale, le_div_iff₀ (by norm_num : (0 : ℝ) < 2048), one_mul]
    exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2048) hscale.le).mpr ((le_max_right _ _).trans hΛ)
  have hη : 0 < η := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hM) 6)
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hallowance := div_pos hterminal (mul_pos (by norm_num : (0 : ℝ) < 128) hscale)
  have hτ : 0 < τ := finiteRegistryTolerance_pos cells hallowance
  obtain ⟨_, _, hhigh⟩ := hu.exists_retainedTransition_aboveFloor_registry hν.le
  obtain ⟨high, _⟩ := hhigh (M := M) hr hrs hs hτ N
  obtain ⟨transport⟩ := hu.exists_retainedFloorTransportRegistry hν.le hr hrs hs hτ N
  refine ⟨high, transport, ?_⟩
  intro extra active A hA S hS q test run hq htotal
  have hqT := hq.2.trans hs
  have hΛ₀scale : Λ₀ ≤ scale := (le_max_left _ _).trans ((le_max_left _ _).trans hΛ)
  rcases hcapOrHit hΛ₀scale hfloor hq.1.le hqT with ⟨hcap, _⟩ |
    ⟨t, ht, hhit, hfirst, hfresh, hpackets, hpay | hparent⟩
  · refine Or.inl ⟨hcap, ?_⟩
    have hKM (k : ℤ) (hk : k ∈ ret.shells) : M ≤ periodicDyadicScale k := ret.shell_scale_ge hk
    let W (i : CellLabel) := if i.1 then 0 else (test i).floorLowLowWork hu M r q
    let J := cells.filter (fun i => i.1 = false)
    have hsumEq : (∑ i ∈ cells, |W i|) = ∑ i ∈ J, |(test i).floorLowLowWork hu M r q| := by
      dsimp only [J]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hi : i.1 <;> simp [W, hi]
    have hsumRaw := hsum ret N extra active A hA S hS hν hr hq.1.le hqT hM hη hKM hcap J (fun _ => q)
      (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ => ⟨hq.1.le, le_rfl⟩)
    have hmeasure : (μ (Ioc r q)).toReal ≤ budget :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ ht => ⟨ht.1, ht.2.trans_lt hqT⟩))
    have hdebit : scale * (ν * ∑ i ∈ cells, |W i|) < ν * (terminal / 128) := calc
      _ ≤ scale * (C * (M ^ 3 * Real.sqrt M) * η * (μ (Ioc r q)).toReal) := by
        rw [hsumEq]
        exact mul_le_mul_of_nonneg_left hsumRaw hscale.le
      _ = C * (scale * (M ^ 3 * Real.sqrt M) * η) * (μ (Ioc r q)).toReal := by ring
      _ = C * ((2048 : ℝ) ^ (5 / 2 : ℝ) * scale ^ (-(1 / 4 : ℝ))) * (μ (Ioc r q)).toReal := by
        rw [resetFloor_static_debit_coefficient hscale hfloor]
      _ ≤ coefficient * scale ^ (-(1 / 4 : ℝ)) := by
        calc
          _ ≤ C * ((2048 : ℝ) ^ (5 / 2 : ℝ) * scale ^ (-(1 / 4 : ℝ))) * budget :=
            mul_le_mul_of_nonneg_left hmeasure (by positivity)
          _ = _ := by dsimp only [coefficient]; ring
      _ < _ := hΛ₁ _ ((le_max_right _ _).trans ((le_max_left _ _).trans hΛ))
    by_contra hnone
    let H (i : CellLabel) := (test i).highInputWork hu M r q
    let R (i : CellLabel) := (test i).floorTransportResidualWork M u r q
    have hbounded (i : CellLabel) (hi : i ∈ cells) : |H i| ≤ τ ∧ |R i| ≤ τ := by
      constructor
      · exact le_of_not_gt fun hb => hnone ⟨i, hi, Or.inl (high.first_crossing (test i) ⟨hq.1, hq.2.le⟩ hb)⟩
      · exact le_of_not_gt fun hb => hnone ⟨i, hi, Or.inr (transport.first_crossing (test i) hKM ⟨hq.1, hq.2.le⟩ hb)⟩
    have hresidual : ∑ i ∈ cells, (|H i| + |R i|) ≤ terminal / (128 * scale) := by
      simpa only [abs_zero, add_zero] using finiteRegistry_sum_three_work_le cells hallowance H R
        (fun _ => (0 : ℝ)) (fun i hi => ⟨(hbounded i hi).1, (hbounded i hi).2, by simpa using hτ.le⟩)
    have htotalAbs : (∑ i ∈ cells, |run i q|) ≤ (∑ i ∈ cells, (|H i| + |R i|)) + ∑ i ∈ cells, |W i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hrun : run i q = H i + R i + W i := calc
        _ = (test i).runningWork u r q :=
          (ret.receiverCellTestAt_runningWork N extra active A hA S hS i q).symm
        _ = _ := hu.retainedTransitionWork_eq_high_add_floor_terms hr hq.1.le hqT hKM (test i)
      rw [hrun]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hscaled := mul_le_mul_of_nonneg_left htotalAbs hscale.le
    rw [htotal, mul_add] at hscaled
    have hhighBound := mul_le_mul_of_nonneg_left hresidual hscale.le
    rw [show scale * (terminal / (128 * scale)) = terminal / 128 by field_simp [hscale.ne']] at hhighBound
    have hfloorBound : scale * (∑ i ∈ cells, |W i|) < terminal / 128 := by
      apply lt_of_mul_lt_mul_left _ hν.le
      convert hdebit using 1
      ring
    linarith only [hscaled, hhighBound, hfloorBound]
  · exact Or.inr ⟨t, ht, hhit, hfirst, hfresh, hpackets, Or.inl hpay⟩
  · exact Or.inr ⟨t, ht, hhit, hfirst, hfresh, hpackets, Or.inr (hparent ret.shells)⟩

#print axioms exists_widened_totalSource_classification

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
