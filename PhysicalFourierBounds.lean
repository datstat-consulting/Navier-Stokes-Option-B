import PhysicalFourierEvolution
import GradientPlancherel

/-!
# Heat bounds for the Fourier mass of a regular solution

The mode equation gives a finite-block estimate with a damped initial
contribution. The forcing bound uses the full Fourier mass and is
independent of the number of output modes.
-/

open MeasureTheory Set

namespace NavierStokes

private theorem shifted_heat_kernel {r s : ℝ} (hrs : r ≤ s) :
    IntervalIntegrable (fun t => (Real.sqrt (s - t))⁻¹) volume r s ∧
      (∫ t in r..s, (Real.sqrt (s - t))⁻¹) = 2 * Real.sqrt (s - r) := by
  have harg (t : ℝ) : (s - r) - (t + -r) = s - t := by ring
  constructor
  · have hint := (intervalIntegrable_inv_sqrt_sub (sub_nonneg.mpr hrs)).comp_add_right (-r)
    simpa only [harg, sub_neg_eq_add, zero_add, sub_add_cancel] using hint
  · have he := intervalIntegral.integral_comp_add_right (a := r) (b := s)
      (fun t => (Real.sqrt ((s - r) - t))⁻¹) (-r)
    have heq (t : ℝ) : (s - r) - (t - r) = s - t := by ring
    simp only [add_neg_cancel, ← sub_eq_add_neg, heq] at he
    exact he.trans (integral_inv_sqrt_sub (sub_nonneg.mpr hrs))

theorem SolvesOn.continuousOn_fourierMass {T s ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hs : s < T) :
    ContinuousOn (fun t => fourierMass (velocityFourierCoeff (fun x => u (x, t)))) (Icc 0 s) := by
  obtain ⟨g, hg, _, hdom⟩ :=
    (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs).summable_majorant 0
  refine continuousOn_tsum (fun k => (hu.continuousOn_velocityFourierCoeff hs k).norm) hg ?_
  intro k t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simpa only [waveWeight, pow_zero, one_mul] using hdom t ht k

/-- The regular solution inherits the same heat estimate as the Galerkin approximations.
    The linear part retains any common upper bound for the heat factors on the output block. -/
theorem SolvesOn.sum_fourierModes_le_damped_initial {T ν r s B A : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hB : 0 ≤ B)
    (P : Finset WaveVector) (hA : ∀ k ∈ P, heatFactor ν (s - r) k ≤ A) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    (∀ t ∈ Icc r s, fourierMass (c t) ≤ B) →
    (∑ k ∈ P, ‖c s k‖) ≤ A * (∑ k ∈ P, ‖c r k‖) +
      (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt (s - r) := by
  intro c hbound
  let F (k : WaveVector) (t : ℝ) := heatFactor ν (s - t) k • fullProjectedConvection (c t) (c t) k
  let C := 12 * B ^ 2 / Real.sqrt ν
  let g (t : ℝ) := C * (Real.sqrt (s - t))⁻¹
  have hsub : Icc r s ⊆ Icc 0 s := Icc_subset_Icc_left hr
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hc (k : WaveVector) := hu.continuousOn_velocityFourierCoeff hs k
  have hF (k : WaveVector) : ContinuousOn (F k) (Icc r s) :=
    continuousOn_heat_weighted k ((smooth_lerayMode k).continuous.comp_continuousOn
      ((continuousOn_fullConvection hdec hdec hc hc k).mono hsub))
  have hsum :
      (∑ k ∈ P, ‖c s k‖) ≤ ∑ k ∈ P, (A * ‖c r k‖ + ∫ t in r..s, ‖F k t‖) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hD : c s k = heatFactor ν (s - r) k • c r k - ∫ t in r..s, F k t :=
      hu.velocityFourierCoeff_duhamel hν hr hrs hs k
    rw [hD]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (intervalIntegral.norm_integral_le_integral_norm hrs))
    rw [norm_real_smul_complexVelocity, abs_of_nonneg (show 0 ≤ heatFactor ν (s - r) k from Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hA k hk) (norm_nonneg _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← intervalIntegral.integral_finset_sum
    (fun k _ => (hF k).norm.intervalIntegrable_of_Icc hrs)] at hsum
  have hg := (shifted_heat_kernel hrs).1.const_mul C
  have hmajor (t : ℝ) (ht : t ∈ Ioo r s) : (∑ k ∈ P, ‖F k t‖) ≤ g t := by
    obtain ⟨_, _, hmoment⟩ := hdec.uniform_moment 0
    have hmass : Summable (fun k => ‖c t k‖) := by
      simpa only [waveWeight, pow_zero, one_mul] using (hmoment t (hsub (Ioo_subset_Icc_self ht))).1
    have hB' := hbound t (Ioo_subset_Icc_self ht)
    have hsm : fourierMass (c t) * fourierMass (c t) ≤ B ^ 2 := by
      rw [sq]
      exact mul_le_mul hB' hB' (fourierMass_nonneg _) hB
    calc
      _ ≤ 12 * (Real.sqrt (ν * (s - t)))⁻¹ * (fourierMass (c t) * fourierMass (c t)) := by
        refine sum_norm_smul_fullProjectedConvection_le hmass hmass P _ (by positivity) fun k _ => ?_
        rw [abs_of_nonneg (show 0 ≤ heatFactor ν (s - t) k from Real.exp_nonneg _)]
        exact heatFactor_mul_wave_le hν (sub_pos.mpr ht.2) k
      _ ≤ 12 * (Real.sqrt (ν * (s - t)))⁻¹ * B ^ 2 :=
        mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = g t := by
        dsimp [g, C]
        rw [Real.sqrt_mul hν.le, mul_inv_rev, div_eq_mul_inv]
        ring
  have hi : (∫ t in r..s, ∑ k ∈ P, ‖F k t‖) ≤ ∫ t in r..s, g t :=
    intervalIntegral.integral_mono_on_of_le_Ioo hrs
      ((continuousOn_finset_sum _ fun k _ => (hF k).norm).intervalIntegrable_of_Icc hrs) hg hmajor
  refine (hsum.trans (add_le_add le_rfl hi)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, (shifted_heat_kernel hrs).2]
  dsimp [C]
  ring

theorem SolvesOn.fourierMass_le_initial_add_heat {T ν r s B : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hB : 0 ≤ B) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    (∀ t ∈ Icc r s, fourierMass (c t) ≤ B) →
    fourierMass (c s) ≤ fourierMass (c r) +
      (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt (s - r) := by
  intro c hbound
  have hmass {t} (ht : t ∈ Ico 0 T) : Summable (fun k => ‖c t k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using
      summable_weighted_velocityFourierCoeff (hu.smoothPeriodicSolenoidal_slice ht) 0
  apply (hmass ⟨hr.trans hrs, hs⟩).tsum_le_of_sum_le
  intro P
  have hheat (k : WaveVector) : heatFactor ν (s - r) k ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (viscousRate_nonneg hν.le k)) (sub_nonneg.mpr hrs))
  have h := hu.sum_fourierModes_le_damped_initial hν hr hrs hs hB P (fun k _ => hheat k) hbound
  rw [one_mul] at h
  exact h.trans (add_le_add ((hmass ⟨hr, hrs.trans_lt hs⟩).sum_le_tsum P
    (fun _ _ => norm_nonneg _)) le_rfl)

end NavierStokes
