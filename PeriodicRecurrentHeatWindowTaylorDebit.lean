import PeriodicMovingTaylorPairing
import PeriodicRecurrentExitSequence

open MeasureTheory Set

namespace NavierStokes

/-- The detector windows with equal cap and frontier have a fixed
    normalized duration. This applies to the floor receiver and the
    annular heat-source bundle. -/
theorem ownershipHeatWindowLength_equal_cap (ν : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ownershipHeatWindowLength ν 1 δ δ = ν⁻¹ := by
  have hratio : 2 * δ / δ = 2 := by field_simp [hδ.ne']
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith only [h]
  simp [ownershipHeatWindowLength, hratio, max_eq_left hlog, one_div]

theorem ownershipHeatWindowStart_equal_cap_duration_le
    {ν δ M reset t : ℝ} (hδ : 0 < δ) :
    t - ownershipHeatWindowStart ν 1 δ δ M reset t ≤ 1 / (ν * M ^ 2) := by
  have hstart : t - ownershipHeatWindowLength ν 1 δ δ / M ^ 2 ≤
      ownershipHeatWindowStart ν 1 δ δ M reset t := le_max_right _ _
  rw [ownershipHeatWindowLength_equal_cap ν hδ, ← one_div, div_div] at hstart
  linarith only [hstart]

theorem SolvesOn.HasFloorReceiverHeatPackets.physical_window
    {T ν M η reset t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (h : hu.HasFloorReceiverHeatPackets M η reset t)
    (hM : 0 < M) (hη : 0 < η) :
    let δ := Real.sqrt M * η
    let a := ownershipHeatWindowStart ν 1 δ δ M reset t
    reset ≤ a ∧ a < t ∧ t - a ≤ 1 / (ν * M ^ 2) := by
  intro δ a
  exact ⟨h.1, h.2.1, ownershipHeatWindowStart_equal_cap_duration_le
    (mul_pos (Real.sqrt_pos.mpr hM) hη)⟩

theorem SolvesOn.HasAnnularHeatSourceBundle.physical_window
    {T ν M δ reset t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (h : hu.HasAnnularHeatSourceBundle M δ reset t) (hδ : 0 < δ) :
    let a := ownershipHeatWindowStart ν 1 δ δ M reset t
    reset ≤ a ∧ a < t ∧ t - a ≤ 1 / (ν * M ^ 2) :=
  ⟨h.1, h.2.1, ownershipHeatWindowStart_equal_cap_duration_le hδ⟩

/-- The staged square-root-frequency detector uses a physical heat window
    with the inherited-coefficient logarithm still in its duration. -/
theorem SolvesOn.HasTransportHeatPackets.physical_window_sqrt
    {T ν ρ scale R A reset t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {D : Finset WaveVector} {v : WaveVector → ComplexVelocity}
    (h : hu.HasTransportHeatPackets D v (ρ * Real.sqrt scale) R A reset t) (hscale : 0 ≤ scale) :
    let cap := max 1 (Real.sqrt (cellEnergy 0 u₀))
    let a := ownershipHeatWindowStart ν (ρ * Real.sqrt scale) A cap 1 reset t
    reset ≤ a ∧ a < t ∧ t - a ≤ max 1 (Real.log (2 * cap / A)) / (ν * (ρ ^ 2 * scale)) := by
  intro cap a
  refine ⟨h.1, h.2.1, ?_⟩
  simpa only [ownershipHeatWindowLength, mul_pow, Real.sq_sqrt hscale] using h.2.2.1

private theorem floorTaylorWork_le_local_receiver
    {T r s scale M R H a b C : ℝ} {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    {u : Velocity}
    (hr : 0 ≤ r) (hs : s < T) (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (test : PeriodicRetainedTransitionTest K N E L) (chart : FloorTaylorChart r s (R / scale))
    (hTaylor : ∀ t ∈ Ico 0 T, ∀ (x y : Space),
      let U := periodicLowFrequencyVelocity M (fun z => u (z, t))
      ‖U y - U x - fderiv ℝ U x (y - x)‖ ≤ C * M ^ (7 / 2 : ℝ) * ‖y - x‖ ^ 2)
    (hreceiver : ∀ t ∈ Icc a b,
      cellIntegral 0 (fun y => ‖test.movingTaylorReceiverAt chart M
        (fun q => velocityFourierCoeff (fun x => u (x, q))) t y‖) ≤ H) :
    |periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector u chart.center chart.cutoff a b| ≤
      3 * C * M ^ (7 / 2 : ℝ) * (R / scale) ^ 2 * H * (b - a) := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let Ψ := test.movingTaylorReceiverAt chart M c
  let U (t : ℝ) := periodicLowFrequencyVelocity M (fun y => u (y, t))
  let rem (t : ℝ) (x : Space) := spatialAffineRemainder (U t) (chart.center t) (x - chart.center t)
  let work (t : ℝ) := cellIntegral 0 (fun x => dotVelocity (Ψ t x) (rem t x))
  have hwork : periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector u chart.center chart.cutoff a b =
      ∫ t in a..b, work t := by
    simp only [periodicFloorTaylorRunningWork, work, Ψ, rem, U, c, PeriodicRetainedTransitionTest.movingTaylorReceiverAt,
      dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hwork, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hab] at ht
  have htChart : t ∈ Icc r s := ⟨ha.trans ht.1.le, ht.2.trans hb⟩
  have htReg : t ∈ Ico 0 T := ⟨hr.trans htChart.1, htChart.2.trans_lt hs⟩
  have hχ : Continuous (fun y => chart.cutoff (t, y)) :=
    continuousOn_univ.mp (chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨htChart, mem_univ _⟩))
  have hΨ : Continuous (Ψ t) := hχ.smul
    (smooth_periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector (c t)).continuous
  have hrem : Continuous (rem t) := by
    have hUc := (smooth_periodicLowFrequencyVelocity M (fun y => u (y, t))).continuous
    change Continuous (fun x => U t (chart.center t + (x - chart.center t)) - U t (chart.center t) -
      fderiv ℝ (U t) (chart.center t) (x - chart.center t))
    simp only [add_sub_cancel]
    exact (hUc.sub continuous_const).sub
      ((fderiv ℝ (U t) (chart.center t)).continuous.comp (continuous_id.sub continuous_const))
  let D := 3 * C * M ^ (7 / 2 : ℝ) * (R / scale) ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hpoint (y : Space) (hy : y ∈ periodicCell 0) :
      |dotVelocity (Ψ t y) (rem t y)| ≤ D * ‖Ψ t y‖ := by
    by_cases hχy : chart.cutoff (t, y) = 0
    · have hzero : Ψ t y = 0 := by simp [Ψ, PeriodicRetainedTransitionTest.movingTaylorReceiverAt, hχy]
      simp [hzero, dotVelocity]
    have hcore := chart.cutoffRadius t htChart y hy hχy
    have hremBound : ‖rem t y‖ ≤ C * M ^ (7 / 2 : ℝ) * (R / scale) ^ 2 := by
      calc
        _ ≤ C * M ^ (7 / 2 : ℝ) * ‖y - chart.center t‖ ^ 2 := by
          simpa only [rem, U, spatialAffineRemainder, add_sub_cancel] using hTaylor t htReg (chart.center t) y
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcore 2) (by positivity)
    calc
      _ ≤ 3 * (‖Ψ t y‖ * ‖rem t y‖) := abs_dotVelocity_le _ _
      _ ≤ 3 * (‖Ψ t y‖ * (C * M ^ (7 / 2 : ℝ) * (R / scale) ^ 2)) := by gcongr
      _ = D * ‖Ψ t y‖ := by dsimp only [D]; ring
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∫ y in periodicCell 0, |dotVelocity (Ψ t y) (rem t y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y in periodicCell 0, D * ‖Ψ t y‖ := setIntegral_mono_on
      (cell_integrable (continuous_dotVelocity hΨ hrem).abs 0)
      (cell_integrable (continuous_const.mul hΨ.norm) 0) measurableSet_Icc hpoint
    _ = D * cellIntegral 0 (fun y => ‖Ψ t y‖) := by rw [integral_const_mul]; rfl
    _ ≤ D * H := mul_le_mul_of_nonneg_left (hreceiver t ⟨ht.1.le, ht.2⟩) hD

set_option maxHeartbeats 3000000 in
/-- The root-weighted signed Taylor work of a retained receiver is bounded
    on a subinterval of the selected equal-cap heat window. With a receiver
    band of order `scale^β`, the exponent is `17/18 - 2*β`. -/
theorem SolvesOn.exists_selectedHeatWindow_floorTaylorDebit
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C ≥ (0 : ℝ), ∀ {r s scale M R H a b bandScale δ reset terminal cutoffFactor bandFactor β : ℝ}
      {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ},
      0 ≤ r → s < T → r ≤ a → a ≤ b → b ≤ s → 0 < scale → 1 ≤ M → 0 ≤ H →
      0 < δ → 0 < cutoffFactor → M ≤ cutoffFactor * scale ^ (5 / 9 : ℝ) →
      0 < bandFactor → bandFactor * scale ^ β ≤ bandScale →
      ownershipHeatWindowStart ν 1 δ δ bandScale reset terminal ≤ a → b ≤ terminal →
      ∀ (test : PeriodicRetainedTransitionTest K N E L) (chart : FloorTaylorChart r s (R / scale)),
      (∀ t ∈ Icc a b, cellIntegral 0 (fun y => ‖test.movingTaylorReceiverAt chart M
        (fun q => velocityFourierCoeff (fun x => u (x, q))) t y‖) ≤ H) →
      scale * |periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound test.selector u chart.center chart.cutoff a b| ≤
        (3 * C * cutoffFactor ^ (7 / 2 : ℝ) * R ^ 2 * H / (ν * bandFactor ^ 2)) *
          scale ^ ((17 / 18 : ℝ) - 2 * β) := by
  obtain ⟨C, hC, hbound⟩ := hu.exists_periodicLowFrequencyVelocity_affine_bounds hν.le
  refine ⟨C, hC, ?_⟩
  intro r s scale M R H a b bandScale δ reset terminal cutoffFactor bandFactor β K N E L
    hr hs ha hab hb hscale hM hH hδ hcutoffFactor hMbound hbandFactor hband haWindow hbWindow test chart hreceiver
  have hTaylor (t : ℝ) (ht : t ∈ Ico 0 T) (x y : Space) := (hbound t ht M hM x).2 y
  have hwork := floorTaylorWork_le_local_receiver hr hs ha hab hb hC (zero_le_one.trans hM) test chart hTaylor hreceiver
  have hbandPos : 0 < bandFactor * scale ^ β := mul_pos hbandFactor (Real.rpow_pos_of_pos hscale _)
  have hdur : b - a ≤ 1 / (ν * (bandFactor * scale ^ β) ^ 2) := by
    have hwin := ownershipHeatWindowStart_equal_cap_duration_le (ν := ν) (M := bandScale)
      (reset := reset) (t := terminal) hδ
    calc
      _ ≤ terminal - ownershipHeatWindowStart ν 1 δ δ bandScale reset terminal := sub_le_sub hbWindow haWindow
      _ ≤ _ := hwin
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbandPos.le hband 2) hν.le)
  have hpow : M ^ (7 / 2 : ℝ) ≤ cutoffFactor ^ (7 / 2 : ℝ) * scale ^ (35 / 18 : ℝ) := by
    calc
      _ ≤ (cutoffFactor * scale ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) :=
        Real.rpow_le_rpow (zero_le_one.trans hM) hMbound (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hcutoffFactor.le (Real.rpow_nonneg hscale.le _), ← Real.rpow_mul hscale.le]
        congr 1
        norm_num
  calc
    _ ≤ scale * (3 * C * M ^ (7 / 2 : ℝ) * (R / scale) ^ 2 * H * (b - a)) :=
      mul_le_mul_of_nonneg_left hwork hscale.le
    _ ≤ scale * (3 * C * (cutoffFactor ^ (7 / 2 : ℝ) * scale ^ (35 / 18 : ℝ)) * (R / scale) ^ 2 * H *
        (1 / (ν * (bandFactor * scale ^ β) ^ 2))) := by
      have hlength : 0 ≤ b - a := sub_nonneg.mpr hab
      gcongr
    _ = (3 * C * cutoffFactor ^ (7 / 2 : ℝ) * R ^ 2 * H / (ν * bandFactor ^ 2)) *
        (scale ^ (35 / 18 : ℝ) / (scale * (scale ^ β) ^ 2)) := by
      field_simp [hν.ne', hbandFactor.ne', hscale.ne', (Real.rpow_pos_of_pos hscale β).ne']
    _ = _ := by
      have hden : scale * (scale ^ β) ^ 2 = scale ^ ((1 : ℝ) + β * 2) := by
        rw [← Real.rpow_natCast (scale ^ β) 2, ← Real.rpow_mul hscale.le, Real.rpow_add hscale, Real.rpow_one]
        norm_num
      rw [hden, ← Real.rpow_sub hscale]
      congr 2
      ring

end NavierStokes
