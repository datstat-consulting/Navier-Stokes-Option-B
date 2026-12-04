import PeriodicAffineTwoLowPointwise

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- Integrating a test supported on two low inputs costs the initial
    energy, the squared cutoff, and the square root of the time length. -/
theorem SolvesOn.norm_integral_inner_twoLowSource_le
    {T ν r s M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hM : 0 ≤ M)
    (J : Finset PeriodicSourceIndex) (g : ℝ → PhysicalPeriodicSource)
    (hJ : ∀ z ∈ J, z.1.1 ∈ annularCutoffModes M ∧ z.2.1 ∈ annularCutoffModes M)
    (hG : ∀ q ∈ Ioc r s, ∀ z ∉ J, physicalPeriodicSourceBasis.repr (g q) z = 0)
    (hg : MemLp g 2 (ownershipTimeMeasure r s)) :
    ‖∫ q in Ioc r s, ⟪g q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ≤
      ‖hg.toLp g‖ * (M ^ 2 * cellEnergy 0 u₀) * Real.sqrt (s - r) := by
  let μ := ownershipTimeMeasure r s
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let c := M ^ 2 * cellEnergy 0 u₀
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) (cellEnergy_nonneg 0 u₀)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hμ : μ.real univ = s - r := by
    change (volume.restrict (Ioc r s)).real univ = _
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hrs)]
  have hF : MemLp F 2 μ := hu.memLp_physicalPeriodicSource hr hs
  have hpair : Integrable (fun q => ⟪g q, F q⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hF.toLp F)).congr ?_
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp] with q hqG hqF
    rw [hqG, hqF]
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := by simpa using (memLp_const 1)
  have hgnorm : MemLp (fun q => ‖g q‖) (ENNReal.ofReal 2) μ := by simpa using hg.norm
  have hL1 : Integrable (fun q => ‖g q‖) μ := hg.norm.integrable (by norm_num)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun q => norm_nonneg (g q)))
    (Eventually.of_forall (fun _ : ℝ => (zero_le_one : (0 : ℝ) ≤ 1))) hgnorm hone
  have hnormLp : ‖hg.toLp g‖ ^ 2 = ∫ q, ‖g q‖ ^ 2 ∂μ := by
    calc
      _ = ∫ q, ‖(hg.toLp g) q‖ ^ 2 ∂μ := (integral_sq_norm_lp_eq _).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with q hq
        rw [hq]
  have hbound : ∫ q, ‖g q‖ ∂μ ≤ ‖hg.toLp g‖ * Real.sqrt (s - r) := by
    simp only [mul_one, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow, integral_const, smul_eq_mul, hμ, mul_one] at hholder
    rwa [← hnormLp, Real.sqrt_sq (norm_nonneg _)] at hholder
  calc
    _ ≤ ∫ q, ‖⟪g q, F q⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ q, c * ‖g q‖ ∂μ := by
      apply integral_mono_ae hpair.norm (hL1.const_mul c)
      filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r s) from measurableSet_Ioc)] with q hq
      have hqreg : q ∈ Ico 0 T := ⟨hr.trans hq.1.le, lt_of_le_of_lt hq.2 hs⟩
      simpa only [c, F, mul_comm] using hu.norm_inner_twoLowSource_le_test_initialEnergy hν hqreg hM J (g q) hJ (hG q hq)
    _ = c * ∫ q, ‖g q‖ ∂μ := integral_const_mul _ _
    _ ≤ c * (‖hg.toLp g‖ * Real.sqrt (s - r)) := mul_le_mul_of_nonneg_left hbound hc
    _ = _ := by dsimp only [c]; ring

end NavierStokes
