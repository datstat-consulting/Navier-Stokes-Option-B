import PeriodicAugmentedTerminalFloorQueue
import PeriodicFlexibleReceiverFloorDecay
import PeriodicStrainFloorQueue

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

private theorem secondHeat_causal_cutoff_range {scale : ℝ} (hscale : (64 : ℝ) ^ 2 ≤ scale) :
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

/-- The second-heat cutoff also satisfies the short affine-chart condition. -/
private theorem secondHeat_affine_cutoff {scale : ℝ} (hscale : 1 ≤ scale) :
    (4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 3 ≤ scale ^ 2 := by
  have hsqrt₀ : 0 ≤ Real.sqrt scale := Real.sqrt_nonneg _
  have hsqrt₂ : (Real.sqrt scale) ^ 2 = scale := Real.sq_sqrt (by linarith)
  have hsqrt_le : Real.sqrt scale ≤ scale := by nlinarith
  have hM₀ : 0 ≤ 4 * RecurrentBlockBandExit.heatInputFloor scale := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]; positivity
  have hM : 4 * RecurrentBlockBandExit.heatInputFloor scale ≤ Real.sqrt scale := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]; linarith
  have hcube : (4 * RecurrentBlockBandExit.heatInputFloor scale) ^ 3 ≤ (Real.sqrt scale) ^ 3 :=
    pow_le_pow_left₀ hM₀ hM 3
  have hrootcube : (Real.sqrt scale) ^ 3 ≤ scale ^ 2 := by
    calc
      _ = scale * Real.sqrt scale := by rw [pow_succ, hsqrt₂]
      _ ≤ scale * scale := mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
      _ = scale ^ 2 := by ring
  exact hcube.trans hrootcube

set_option maxHeartbeats 5000000 in
/-- At the second-heat cutoff, one retested hull saturates chart work and
    above-floor side sources and controls low work at its signed crossing. -/
theorem SolvesOn.exists_secondHeat_augmented_floorQueue
    {T ν r terminal coreRadius ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hr : r ∈ Ico 0 T) (hterminal : 0 < terminal) (hε : 0 < ε)
    (m : ℕ) (hm : 0 < m) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint),
      s < T → Λ ≤ scale →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν 2 1 →
      terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n →
      scale * highVelocityEnergy (fun x => u (x, r))
        (min floor (RecurrentBlockBandExit.heatInputFloor scale / 4) / 2) ≤ terminal / 8 →
      LowFrequencyTaylorBounds u T (4 * RecurrentBlockBandExit.heatInputFloor scale) scale coreRadius ε ∧
      (∀ scaleUnit : ℝˣ, (scaleUnit : ℝ) = scale →
        ShortLowFrequencyCharts ν r s (4 * RecurrentBlockBandExit.heatInputFloor scale) 2 1 scaleUnit u p basePoint) ∧
      ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ),
      ∃ N : ℕ, N₀ ≤ N ∧ ret.taylorCutoff ≤ N ∧
        8 * (4 * RecurrentBlockBandExit.heatInputFloor scale) ≤ periodicDyadicScale (N : ℤ) ∧
      ∃ τ > (0 : ℝ), ∃ queue : RecurrentBlockBandExit.RegeneratedRetest.FlexibleFloorWorkRegistries
        hu r s (4 * RecurrentBlockBandExit.heatInputFloor scale) scale⁻¹ τ N,
      ∃ split : RecurrentBlockBandExit.RegeneratedRetest.FlexibleFloorWorkSplitRegistry queue,
      let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        let cells := periodicTransitionLabels L N₀
        let hit (active : Register) (i : CellLabel) (q : ℝ) :=
          let run := (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
            (wide.zero_notMem_receiverSignedSection N) u r L
          |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
          (∀ t ∈ Icc r q, ∀ j : CellLabel,
            (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskEnergy u t ≤
              (3 * terminal / 16) / scale)
        (∀ k ∈ wide.shells, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N (wide.receiverSignedSection N)) ∧
        (∀ x ∈ split.contactEvents,
          (∀ n ∈ ownershipInputClusterModes x.1, RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude n) →
            x ∈ wide.events) ∧
        (∀ (chart : FloorTaylorChart r s scale⁻¹) (initial : Register), initial ⊆ ret.events →
          ∃ history : List Register,
            let final := (initial :: history).getLast (by simp)
            (initial :: history).IsChain (split.SignedInserts wide chart A hA S hS cells hit (RecurrentBlockBandExit.heatInputFloor scale)) ∧
            (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ wide.events ∪ split.expandedEvents) ∧
            (∀ active ∈ initial :: history, active ⊆ final) ∧
            (∀ (strainHit : ℝ → Prop) (strainSource : ℝ → FloorTaylorEvent → Prop),
              RecurrentBlockBandExit.RegeneratedRetest.StrainRecordsCover r strainHit strainSource initial →
              RecurrentBlockBandExit.RegeneratedRetest.StrainRecordsCover r strainHit strainSource final) ∧
            history.length ≤ (wide.events ∪ split.expandedEvents).card - initial.card ∧
            (∀ i : CellLabel, terminal / 4 ≤ scale *
              (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) i).maskEnergy u s) ∧
            ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
              (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
                |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                  final part t| ≤ τ) ∧
              (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q →
                split.SideResolved (RecurrentBlockBandExit.heatInputFloor scale) final x q) ∧
              ∀ j ∈ periodicTransitionLabels L N,
                let test := wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j
                scale * (ν * |test.floorLowLowWork hu (4 * RecurrentBlockBandExit.heatInputFloor scale) r q -
                  test.floorLowLowMarkedWork hu (4 * RecurrentBlockBandExit.heatInputFloor scale) queue.chart.packets
                    (floorTaylorQueueMarks final) r q|) ≤ ε) := by
  obtain ⟨C, hC, hdebit⟩ := RecurrentBlockBandExit.RegeneratedRetest.exists_flexibleReceiver_floorLowLow_debit_bound
  obtain ⟨L₀, _, hTaylor⟩ := hu.exists_secondHeat_lowFrequencyTaylorBounds hν.le hr (radius := coreRadius) hε
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  let budget := (μ (Ioo r T)).toReal
  let coefficient := C * Real.sqrt terminal * budget
  have hlim : Tendsto (fun x : ℝ => coefficient * x ^ (-(1 / 6 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul coefficient
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (ε / 2) (half_pos hε))
  let Λ := max ((64 : ℝ) ^ 2) (max L₀ L₁)
  refine ⟨Λ, (by norm_num : (1 : ℝ) ≤ 64 ^ 2).trans (le_max_left _ _), ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint ret hs hlarge htail hseed hreset
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hM := secondHeat_causal_cutoff_range ((le_max_left _ _).trans hlarge)
  let M := 4 * RecurrentBlockBandExit.heatInputFloor scale
  let τ := ε / (6 * scale * ν)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hTaylor' := hTaylor scale ((le_max_left _ _).trans ((le_max_right _ _).trans hlarge))
  have hcharts (scaleUnit : ℝˣ) (hunit : (scaleUnit : ℝ) = scale) :
      ShortLowFrequencyCharts ν r s M 2 1 scaleUnit u p basePoint := by
    apply hu.shortLowFrequencyCharts_of_small_tail hν hr.1 (e.time_mem.1.le.trans e.time_mem.2.le) hs hM.1 (by norm_num)
      zero_lt_one scaleUnit (by simpa [hunit] using e.scale_ge_one)
      (by simpa [M, hunit] using secondHeat_affine_cutoff e.scale_ge_one) htail basePoint
  obtain ⟨L, hL, N₀, σ, hσ, hqueue⟩ :=
    ret.exists_augmentedTerminal_floorQueue hν hu₀ hmean hr.1 hs hterminal hseed hreset m hm
  obtain ⟨N, hN₀, hNold, hMN, queue, split, A, hA, S, hS, hKD, hhigh, hsaturate⟩ :=
    hqueue (M := M) (τ := τ) (zero_lt_one.trans_le hM.1) hτ
  refine ⟨hTaylor', hcharts, L, hL, N₀, σ, hσ, N, hN₀, hNold, hMN, τ, hτ, queue, split, A, hA, S, hS, hKD, hhigh, ?_⟩
  intro chart initial hinit
  obtain ⟨history, hchain, hvalid, hretained, hlength, hterminalRetained, i, hi, q, hq, hhit, hwork, hside⟩ :=
    hsaturate chart initial hinit
  have hstrain (strainHit : ℝ → Prop) (strainSource : ℝ → FloorTaylorEvent → Prop)
      (hcover : RecurrentBlockBandExit.RegeneratedRetest.StrainRecordsCover r strainHit strainSource initial) :
      RecurrentBlockBandExit.RegeneratedRetest.StrainRecordsCover r strainHit strainSource
        ((initial :: history).getLast (by simp)) :=
    hcover.mono (hretained initial (by simp))
  refine ⟨history, hchain, hvalid, hretained, hstrain, hlength, hterminalRetained, i, hi, q, hq, hhit, hwork, hside, ?_⟩
  intro j hj test
  let final := (initial :: history).getLast (by simp)
  let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  have hratio : (3 * terminal / 16) / scale ≤ terminal / scale :=
    div_le_div_of_nonneg_right (by linarith only [hterminal]) hscale.le
  have henergy (t : ℝ) (ht : t ∈ Icc r q) : test.maskEnergy u t ≤ terminal / scale :=
    (hhit.2.2 t ht j).trans hratio
  have hqT : q < T := hq.2.trans hs
  have hpay : (μ (Ioc r q)).toReal ≤ budget :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ ht => ⟨ht.1, ht.2.trans_lt hqT⟩)
  have hτCost : scale * (3 * ν * τ) = ε / 2 := by
    dsimp only [τ]
    field_simp [hscale.ne', hν.ne']; ring
  have hpow : scale * scale ^ (-(7 / 6 : ℝ)) = scale ^ (-(1 / 6 : ℝ)) := by
    nth_rw 1 [← Real.rpow_one scale]
    rw [← Real.rpow_add hscale, show (1 : ℝ) + -(7 / 6 : ℝ) = -(1 / 6 : ℝ) by norm_num]
  have hcost := hdebit wide N queue chart test final hν hr.1 hs hterminal hM.1 hM.2 ⟨hq.1, hq.2.le⟩
    (fun part => hwork j hj part q ⟨hq.1.le, le_rfl⟩) hKD henergy
  calc
    _ ≤ scale * (3 * ν * τ + C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * (μ (Ioc r q)).toReal) :=
      mul_le_mul_of_nonneg_left hcost hscale.le
    _ ≤ scale * (3 * ν * τ + C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * budget) := by gcongr
    _ = ε / 2 + coefficient * scale ^ (-(1 / 6 : ℝ)) := by
      rw [mul_add, hτCost]
      dsimp only [coefficient]
      calc
        _ = ε / 2 + C * Real.sqrt terminal * budget * (scale * scale ^ (-(7 / 6 : ℝ))) := by ring
        _ = _ := by rw [hpow]
    _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl (hL₁ scale ((le_max_right _ _).trans ((le_max_right _ _).trans hlarge))).le
    _ = ε := by ring

end NavierStokes
