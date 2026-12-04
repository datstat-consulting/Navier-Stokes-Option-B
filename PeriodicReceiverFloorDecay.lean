import PeriodicReceiverFloorWorkSaturation

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

set_option maxHeartbeats 3000000 in
/-- The affine and marked Taylor costs decay for any receiver section with
    the same prefix receiver bound, including an enlarged hull. -/
theorem exists_receiver_affine_markedTaylor_decay_bound :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (E : Finset WaveVector) {terminal M q : ℝ}
      (test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff E ret.width),
      0 < ν → 0 ≤ r → s < T → 0 < terminal → 1 ≤ M → M ≤ scale ^ (5 / 9 : ℝ) → q ∈ Ioc r s →
      (∀ t ∈ Icc r q, ∀ j, ‖periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound
        (fun n => if n ∈ retainedRegistryInputModes ret.taylorCutoff E then
          velocityFourierCoeff (fun x => u (x, t)) n else 0) j‖ ≤ Real.sqrt (terminal / scale)) →
      ∀ (chart : FloorTaylorChart r s scale⁻¹) (J : Finset OwnershipSpatialSourceIndex)
        (marked : Finset OwnershipInputPacketIndex),
        ν * (|test.floorChartWork .affine M u chart.center chart.cutoff r q| +
          |test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked r q|) ≤
          C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  obtain ⟨Cₐ, hCₐ, hAffine⟩ := exists_norm_floorAffineSourceTest_le_floor_power
  obtain ⟨Cₜ, hCₜ, hTaylor⟩ := exists_norm_floorTaylorSourceTest_le_floor_power
  refine ⟨Cₐ + 8 * Cₜ, by positivity, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment u₀ u p hu seeds e regs basePoint
    ret E terminal M q test hν hr hs hterminal hM hMscale hq hreceiver chart J marked
  let R := scale⁻¹
  let V := Real.sqrt (terminal / scale)
  let cost := Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ))
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hR : 0 < R := inv_pos.mpr hscale
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hMle : M ≤ scale := hMscale.trans
    ((Real.rpow_le_rpow_of_exponent_le e.scale_ge_one (by norm_num : (5 / 9 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hMR : M * R ≤ 1 := (mul_le_mul_of_nonneg_right hMle hR.le).trans_eq (mul_inv_cancel₀ hscale.ne')
  have hTaylorPower : M ^ 7 * R ^ 5 ≤ M ^ 6 * R ^ 4 := calc
    _ = (M ^ 6 * R ^ 4) * (M * R) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hMR
  have hpow : M ^ (6 : ℕ) ≤ scale ^ (10 / 3 : ℝ) := by
    refine (pow_le_pow_left₀ hM₀ hMscale 6).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le]
    norm_num
  have hpoly : M ^ 6 * R ^ 4 * V ≤ cost := calc
    _ ≤ scale ^ (10 / 3 : ℝ) * R ^ 4 * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (pow_nonneg hR.le _)) hV
    _ = cost := by
      have hpowR : R ^ (4 : ℕ) = scale ^ (-(4 : ℝ)) := by
        dsimp only [R]
        rw [← Real.rpow_natCast, Real.inv_rpow hscale.le]
        exact (Real.rpow_neg hscale.le _).symm
      have hinvSqrt : (Real.sqrt scale)⁻¹ = scale ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hscale.le]
      dsimp only [V, cost]
      rw [Real.sqrt_div hterminal.le, div_eq_mul_inv (Real.sqrt terminal) (Real.sqrt scale), hpowR, hinvSqrt]
      calc
        _ = Real.sqrt terminal * ((scale ^ (10 / 3 : ℝ) * scale ^ (-(4 : ℝ))) * scale ^ (-(1 / 2 : ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_add hscale, ← Real.rpow_add hscale]; norm_num
  have hχ (t : ℝ) (ht : t ∈ Icc r s) : Continuous (fun x => chart.cutoff (t, x)) :=
    continuousOn_univ.mp (chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hv (t : ℝ) (ht : t ∈ Icc r q) := hreceiver t ht
  let μ := (dissipationMeasure T ν 0 u (Ioc r q)).toReal
  have hₐ : ν * |test.floorChartWork .affine M u chart.center chart.cutoff r q| ≤ Cₐ * cost * μ := by
    refine test.mul_abs_floorChartWork_le_dissipation hu .affine chart hν hr le_rfl hq.1.le hq.2 hs ?_
    intro t ht
    have ht' : t ∈ Icc r s := ⟨ht.1, ht.2.trans hq.2⟩
    calc
      _ ≤ Cₐ * M ^ 6 * R ^ 4 * V :=
        hAffine M hM test.shells ret.taylorCutoff E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
          test.selector test.selectorMeasurable test.selectorBound _ V hV (hv t ht) R hR.le
          (chart.center t) (fun x => chart.cutoff (t, x)) (hχ t ht') (chart.cutoffBound t ht') (chart.cutoffRadius t ht')
      _ = Cₐ * (M ^ 6 * R ^ 4 * V) := by ring
      _ ≤ Cₐ * cost := mul_le_mul_of_nonneg_left hpoly hCₐ.le
  have hₜ : ν * |test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked r q| ≤
      (8 * Cₜ) * cost * μ := by
    refine test.mul_abs_floorTaylorMarkedWork_le_dissipation hu chart J marked
      hν hr le_rfl hq.1.le hq.2 hs (show 0 < (8 * Cₜ) * cost by dsimp only [cost]; positivity) ?_
    intro t ht
    have ht' : t ∈ Icc r s := ⟨ht.1, ht.2.trans hq.2⟩
    calc
      _ ≤ Cₜ * M ^ 7 * (R ^ 2 * min 1 ((2 * |R|) ^ 3)) * V :=
        hTaylor M hM test.shells ret.taylorCutoff E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
          test.selector test.selectorMeasurable test.selectorBound _ V hV (hv t ht) R
          (chart.center t) (fun x => chart.cutoff (t, x)) (hχ t ht') (chart.cutoffBound t ht') (chart.cutoffRadius t ht')
      _ ≤ Cₜ * M ^ 7 * (R ^ 2 * (2 * R) ^ 3) * V := by
        rw [abs_of_pos hR]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg R)) (by positivity)) hV
      _ = (8 * Cₜ) * ((M ^ 7 * R ^ 5) * V) := by ring
      _ ≤ (8 * Cₜ) * cost := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hTaylorPower hV).trans hpoly) (by positivity)
  rw [mul_add]
  exact (add_le_add hₐ hₜ).trans_eq (by dsimp only [cost, μ]; ring)

set_option maxHeartbeats 3000000 in
/-- At a saturated receiver mask, the discrepancy between two-low work
    and its marked part has a tolerance cost and a decaying Taylor cost. -/
theorem exists_receiver_floorLowLow_debit_bound :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) {terminal M τ q : ℝ}
      (queue : ret.FloorWorkRegistries M scale⁻¹ τ) (chart : FloorTaylorChart r s scale⁻¹)
      (test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff
        (ret.receiverSignedSection ret.taylorCutoff) ret.width)
      (active : Finset FloorTaylorEvent),
      0 < ν → 0 ≤ r → s < T → 0 < terminal → 1 ≤ M → M ≤ scale ^ (5 / 9 : ℝ) →
      q ∈ Ioc r s →
      (∀ part, |queue.work chart test active part q| ≤ τ) →
      (∀ t ∈ Icc r q, test.maskEnergy u t ≤ terminal / scale) →
      ν * |test.floorLowLowWork hu M r q - test.floorLowLowMarkedWork hu M queue.chart.packets
        (floorTaylorQueueMarks active) r q| ≤ 3 * ν * τ +
          C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  obtain ⟨C, hC, hdecay⟩ := exists_receiver_affine_markedTaylor_decay_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment u₀ u p hu seeds e regs basePoint
    ret terminal M τ q queue chart test active hν hr hs hterminal hM hMscale hq hwork hreceiver
  have hKD : ∀ k ∈ ret.shells, periodicDyadicBandModes k ⊆
      retainedRegistryInputModes ret.taylorCutoff (ret.receiverSignedSection ret.taylorCutoff) := by
    intro k hk n hn
    have hold := ret.shell_subset_taylorInput k hk hn
    have hold' := Finset.mem_filter.mp hold
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hold'.1, hold'.2⟩
  have hreceiver' (t : ℝ) (ht : t ∈ Icc r q) (j : Fin 3) :=
    hu.retainedTransition_receiver_le_sqrt_of_maskEnergy_le
      (show t ∈ Ico 0 T from ⟨hr.trans ht.1, (ht.2.trans hq.2).trans_lt hs⟩)
      test hKD (hreceiver t ht) j
  let marks := floorTaylorQueueMarks active
  let spent (J : Finset OwnershipSpatialSourceIndex) := test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marks r q
  let cost := C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc r q)).toReal
  have hspent (J : Finset OwnershipSpatialSourceIndex) : ν * |spent J| ≤ cost :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg (test.floorChartWork .affine M u
      chart.center chart.cutoff r q))) hν.le).trans
      (hdecay ret _ test hν hr hs hterminal hM hMscale hq hreceiver' chart J marks)
  have hdebit := queue.receiver_abs_floorLowLowWork_sub_marked_le chart test active hν.le hr hs hM
    ⟨hq.1.le, hq.2⟩ hwork
  calc
    _ ≤ ν * ((3 * τ + |spent queue.taylor.packets|) + |spent queue.chart.packets|) :=
      mul_le_mul_of_nonneg_left hdebit hν.le
    _ = 3 * ν * τ + ν * |spent queue.taylor.packets| + ν * |spent queue.chart.packets| := by ring
    _ ≤ 3 * ν * τ + cost + cost := add_le_add (add_le_add le_rfl (hspent _)) (hspent _)
    _ = _ := by dsimp only [cost]; ring

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
