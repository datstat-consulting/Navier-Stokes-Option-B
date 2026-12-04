import PeriodicMovingTaylorPairing
import PeriodicRecurrentRegeneratedRetest

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 2500000 in
private theorem mul_abs_floorTaylorRunningWork_le_dissipation
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius a b B : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (chart : FloorTaylorChart r s radius)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hs : s < T) :
    let G (t : ℝ) := periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t))) (chart.center t) (fun x => chart.cutoff (t, x))
    (∀ t ∈ Icc a b, ‖G t‖ ≤ B) →
    ν * |periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector u chart.center chart.cutoff a b| ≤
      B * (dissipationMeasure T ν 0 u (Ioc a b)).toReal := by
  intro G hbound
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let work (t : ℝ) := (⟪G t, F t⟫_ℂ).re
  have hsub : Icc a b ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have ha₀ := hr.trans ha
  have hbT := hb.trans_lt hs
  obtain ⟨C, hC, hsupp⟩ := chart.cutoffCompact
  have hG : ContinuousOn G (Icc r s) :=
    continuousOn_periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector test.selectorMeasurable test.selectorBound
      (fun t => velocityFourierCoeff (fun x => u (x, t)))
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr))
      chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous C hC hsupp
  have hF : ContinuousOn F (Icc a b) := (hu.continuousOn_physicalPeriodicSource hbT).mono (Icc_subset_Icc_left ha₀)
  have hwork : ContinuousOn work (Icc a b) := Complex.continuous_re.comp_continuousOn ((hG.mono hsub).inner hF)
  have heq : periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector u chart.center chart.cutoff a b = ∫ t in a..b, work t := by
    unfold periodicFloorTaylorRunningWork
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht₀ : t ∈ Ico 0 T := ⟨ha₀.trans ht.1, ht.2.trans_lt hbT⟩
    simpa only [work, F, G, PeriodicRetainedTransitionTest.movingTaylorReceiverAt, dotVelocity,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using
      (hu.movingTaylorReceiverAt_pairing (M := M) (hsub ht) ht₀ test chart).symm
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : ν * |work t| ≤ B * dissipationDensity T ν 0 u t := by
    have ht₀ : t ∈ Ico 0 T := ⟨ha₀.trans ht.1, ht.2.trans_lt hbT⟩
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hnorm : ν * ‖F t‖ = dissipationDensity T ν 0 u t := by
      dsimp only [F]
      rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [hclock]),
        norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, hclock,
        dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht₀]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (G t) (F t)).trans
      (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)))) hν).trans_eq (by rw [mul_left_comm, hnorm])
  have hdiss : IntervalIntegrable (dissipationDensity T ν 0 u) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hbT 0).mono_set fun _ ht => ⟨ha₀.trans ht.1.le, ht.2⟩)
  rw [heq]
  calc
    _ ≤ ∫ t in a..b, ν * |work t| := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := work) hab) hν
    _ ≤ ∫ t in a..b, B * dissipationDensity T ν 0 u t := intervalIntegral.integral_mono_on hab
      ((hwork.abs.intervalIntegrable_of_Icc hab).const_mul ν) (hdiss.const_mul B) hpoint
    _ = _ := by rw [intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν ha₀ hab hbT 0]

namespace RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 3500000 in
/-- The full signed Taylor remainder on a subinterval of the surviving
    test's prefix is controlled by dissipation on that subinterval. -/
theorem exists_uniform_primaryTaylor_dissipationDebit :
    ∃ C > (0 : ℝ),
      ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment terminal M q a d : ℝ}
        {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
        {seeds : Finset WaveVector}
        {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
        {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
        {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
        {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {active : Register} {i : CellLabel},
        0 ≤ ν → 0 ≤ r → s < T → 1 ≤ M → M ≤ scale ^ (5 / 9 : ℝ) → 0 ≤ terminal →
        ret.PrefixReceiverBound S hS terminal → ret.FirstCrossing S hS active i q →
        r ≤ a → a ≤ d → d ≤ q →
        let test := ret.cellTest active (S active) (hS active) i
        let chart := e.taylorChart
        scale * (ν * |periodicFloorTaylorRunningWork M test.shells ret.taylorCutoff ret.sectionModes
          test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.selector u chart.center chart.cutoff a d|) ≤
          C * Real.sqrt terminal * scale ^ (-(11 / 18 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc a d)).toReal := by
  obtain ⟨C, hC, hsource⟩ := exists_norm_floorTaylorSourceTest_le_floor_power
  refine ⟨8 * C, by positivity, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment terminal M q a d u₀ u p hu
    seeds e regs basePoint ret S hS active i hν hr hs hM hMscale hterminal hprefix hcross ha had hd test chart
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hqs : q ≤ s := by
    obtain ⟨stop, hstop, hq, _⟩ := hcross
    exact hq.2.le.trans hstop.2
  let V := Real.sqrt (terminal / scale)
  let R := scale⁻¹
  have hR : 0 < R := inv_pos.mpr hscale
  let budget := (dissipationMeasure T ν 0 u (Ioc a d)).toReal
  have hpay := mul_abs_floorTaylorRunningWork_le_dissipation (M := M)
    (B := (8 * C) * M ^ 7 * R ^ 5 * V) test hu chart hν hr ha had (hd.trans hqs) hs
  have hG : ∀ t ∈ Icc a d,
      ‖periodicFloorTaylorSourceTest M test.shells ret.taylorCutoff ret.sectionModes test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t)))
        (chart.center t) (fun x => chart.cutoff (t, x))‖ ≤ (8 * C) * M ^ 7 * R ^ 5 * V := by
    intro t ht
    have htq : t ∈ Icc r q := ⟨ha.trans ht.1, ht.2.trans hd⟩
    have hts : t ∈ Icc r s := ⟨htq.1, htq.2.trans hqs⟩
    have hχ : Continuous (fun x => chart.cutoff (t, x)) :=
      continuousOn_univ.mp (chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hts, mem_univ _⟩))
    calc
      _ ≤ C * M ^ 7 * (R ^ 2 * min 1 ((2 * |R|) ^ 3)) * V :=
        hsource M hM test.shells ret.taylorCutoff ret.sectionModes test.zeroNotMem test.mask test.maskMeasurable
          test.maskBound test.selector test.selectorMeasurable test.selectorBound _ V (Real.sqrt_nonneg _)
          (hcross.taylorReceiver_le hprefix hr hs t htq) R (chart.center t) (fun x => chart.cutoff (t, x)) hχ
          (chart.cutoffBound t hts) (chart.cutoffRadius t hts)
      _ ≤ C * M ^ 7 * (R ^ 2 * (2 * R) ^ 3) * V := by
        rw [abs_of_pos hR]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)) (by positivity)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hpower : M ^ (7 : ℕ) ≤ scale ^ (35 / 9 : ℝ) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hM) hMscale 7).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le]
    norm_num
  calc
    _ ≤ scale * ((8 * C) * M ^ 7 * R ^ 5 * V * budget) :=
      mul_le_mul_of_nonneg_left (hpay hG) hscale.le
    _ ≤ scale * ((8 * C) * scale ^ (35 / 9 : ℝ) * R ^ 5 * V * budget) := by gcongr
    _ = _ := by
      have hRpow : R ^ (5 : ℕ) = scale ^ (-(5 : ℝ)) := by
        dsimp only [R]
        rw [← Real.rpow_natCast, Real.inv_rpow hscale.le, Real.rpow_neg hscale.le]
        norm_num
      have hVpow : V = Real.sqrt terminal * scale ^ (-(1 / 2 : ℝ)) := by
        dsimp only [V]
        rw [Real.sqrt_div hterminal, div_eq_mul_inv, Real.rpow_neg hscale.le, Real.sqrt_eq_rpow scale]
      rw [hRpow, hVpow]
      have hpow : scale * scale ^ (35 / 9 : ℝ) * scale ^ (-(5 : ℝ)) * scale ^ (-(1 / 2 : ℝ)) =
          scale ^ (-(11 / 18 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one scale]
        rw [← Real.rpow_add hscale, ← Real.rpow_add hscale, ← Real.rpow_add hscale]
        norm_num
      calc
        _ = (8 * C) * Real.sqrt terminal *
            (scale * scale ^ (35 / 9 : ℝ) * scale ^ (-(5 : ℝ)) * scale ^ (-(1 / 2 : ℝ))) * budget := by ring
        _ = _ := by rw [hpow]

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
