import PeriodicCausalTerminalFloorQueue
import PeriodicFlexibleReceiverFloorDecay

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

set_option maxHeartbeats 5000000 in
/-- The exact second-heat cutoff has a finite Taylor queue on the changing
    hull, and a root-scaled low-work estimate at its final signed crossing. -/
theorem SolvesOn.exists_secondHeat_causal_floorQueue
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
      terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n →
      scale * highVelocityEnergy (fun x => u (x, r))
        (min floor (RecurrentBlockBandExit.heatInputFloor scale / 4) / 2) ≤ terminal / 8 →
      LowFrequencyTaylorBounds u T (4 * RecurrentBlockBandExit.heatInputFloor scale) scale coreRadius ε ∧
      ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ),
      ∃ N : ℕ, N₀ ≤ N ∧ ret.taylorCutoff ≤ N ∧
        8 * (4 * RecurrentBlockBandExit.heatInputFloor scale) ≤ periodicDyadicScale (N : ℤ) ∧
      ∃ τ > (0 : ℝ), ∃ queue : RecurrentBlockBandExit.RegeneratedRetest.FlexibleFloorWorkRegistries
        hu r s (4 * RecurrentBlockBandExit.heatInputFloor scale) scale⁻¹ τ N,
      let wide := (ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        let cells := periodicTransitionLabels L N₀
        let hit (active : Register) (i : CellLabel) (q : ℝ) :=
          let run := (wide.receiverSignedStage queue.contactEvents active A hA N (S active) (hS active)).run
            (wide.zero_notMem_receiverSignedSection N) u r L
          |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
          (∀ t ∈ Icc r q, ∀ j : CellLabel,
            (wide.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) j).maskEnergy u t ≤
              (3 * terminal / 16) / scale)
        (∀ k ∈ wide.shells, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N (wide.receiverSignedSection N)) ∧
        (∀ x ∈ queue.contactEvents, x ∈ wide.admittedHeatEvents ∨
          ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < RecurrentBlockBandExit.heatInputFloor scale) ∧
        (∀ (chart : FloorTaylorChart r s scale⁻¹) (initial : Register), initial ⊆ ret.events →
          ∃ history : List Register,
            let final := (initial :: history).getLast (by simp)
            (initial :: history).IsChain (queue.ReceiverSignedInserts wide chart A hA S hS cells hit) ∧
            (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ wide.events ∪ queue.contactEvents) ∧
            (∀ active ∈ initial :: history, active ⊆ final) ∧
            history.length ≤ (wide.events ∪ queue.contactEvents).card - initial.card ∧
            (∀ i : CellLabel, terminal / 4 ≤ scale *
              (wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) i).maskEnergy u s) ∧
            ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
              (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
                |queue.work chart (wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) j)
                  final part t| ≤ τ) ∧
              ∀ j ∈ periodicTransitionLabels L N,
                let test := wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) j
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
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint ret hs hlarge hseed hreset
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hM := secondHeat_causal_cutoff_range ((le_max_left _ _).trans hlarge)
  let M := 4 * RecurrentBlockBandExit.heatInputFloor scale
  let τ := ε / (6 * scale * ν)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hTaylor' := hTaylor scale ((le_max_left _ _).trans ((le_max_right _ _).trans hlarge))
  obtain ⟨L, hL, N₀, σ, hσ, hqueue⟩ :=
    ret.exists_causalTerminal_floorQueue hν hu₀ hmean hr.1 hs hterminal hseed hreset m hm
  obtain ⟨N, hN₀, hNold, hMN, queue, A, hA, S, hS, hKD, hlow, hsaturate⟩ :=
    hqueue (M := M) (τ := τ) (zero_le_one.trans hM.1) hτ
  refine ⟨hTaylor', L, hL, N₀, σ, hσ, N, hN₀, hNold, hMN, τ, hτ, queue, A, hA, S, hS, hKD, hlow, ?_⟩
  intro chart initial hinit
  obtain ⟨history, hchain, hvalid, hretained, hlength, hterminalRetained, i, hi, q, hq, hhit, hwork⟩ :=
    hsaturate chart initial hinit
  refine ⟨history, hchain, hvalid, hretained, hlength, hterminalRetained, i, hi, q, hq, hhit, hwork, ?_⟩
  intro j hj test
  let final := (initial :: history).getLast (by simp)
  let wide := (ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL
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
