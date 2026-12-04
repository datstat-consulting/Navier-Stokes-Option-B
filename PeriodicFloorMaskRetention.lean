import PeriodicConvectionSynthesis

/-!
# Retention on a finite cover above a spectral floor

A complete shell cover keeps the active scales above the floor. With one
shoulder per shell, increasing the amplitude controls the coefficient
deficits of a finite family supported in the cover. Enlarging the hull
preserves those bounds.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector

/-- A finite family of modes separated from the floor has a complete
    Fourier-band cover whose scales stay above the floor. -/
theorem exists_periodicDyadicScaleCover_above_floor (U : Finset WaveVector) (M : ℝ)
    (hU : ∀ n ∈ U, 4 * M ≤ frequencyMagnitude n) :
    ∃ K : Finset ℤ, (∀ k ∈ K, M ≤ periodicDyadicScale k) ∧
      (∀ n ∈ U, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) := by
  classical
  obtain ⟨K, hK⟩ := exists_periodicDyadicScaleCover U
  refine ⟨K.filter (fun k => M ≤ periodicDyadicScale k), fun k hk => (Finset.mem_filter.mp hk).2, ?_⟩
  intro n hn k hk
  have h := (hU n hn).trans_lt (mem_periodicDyadicBandModes.mp hk).2
  exact Finset.mem_filter.mpr ⟨hK n hn k hk, by linarith only [h]⟩

/-- Enlarging the shell set or adding shoulders with the same profiles
    increases the paired soft union. Increasing its amplitude does too. -/
theorem periodicPairedSoftUnionMask_le_of_subset {ι : Type*} {K K' : Finset ℤ} (hK : K ⊆ K')
    {H H' : ℤ → Finset ι} (hH : ∀ k ∈ K, H k ⊆ H' k) (ρ : ℤ → ι → PacketPoint → ℝ)
    {A A' : ℝ} (hA : 0 ≤ A) (hA' : A ≤ A') (L : ℝ) (z : Phase) :
    periodicPairedSoftUnionMask K H ρ A L z ≤ periodicPairedSoftUnionMask K' H' ρ A' L z := by
  by_cases hk : z.1 ∈ K
  · simp only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_pos hk, if_pos (hK hk), softUnionMask]
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    let b (j : ι × Bool) := Real.exp (-(ρ z.1 j.1 (z.2.1, if j.2 then -z.2.2 else z.2.2) / L))
    have hsub : (H z.1).product (Finset.univ : Finset Bool) ⊆ (H' z.1).product Finset.univ :=
      fun _ hi => Finset.mem_product.mpr ⟨hH z.1 hk (Finset.mem_product.mp hi).1, Finset.mem_univ _⟩
    calc
      (∑ j ∈ (H z.1).product (Finset.univ : Finset Bool), A * b j) ≤
          ∑ j ∈ (H z.1).product Finset.univ, A' * b j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right hA' (Real.exp_nonneg _)
      _ ≤ ∑ j ∈ (H' z.1).product Finset.univ, A' * b j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => mul_nonneg (hA.trans hA') (Real.exp_nonneg _))
  · have hzero : periodicPairedSoftUnionMask K H ρ A L z = 0 := by
      simp only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk]
    rw [hzero]
    exact (periodicPairedSoftUnionMask_bounds K' H' ρ (L := L) (hA.trans hA') z).1

private theorem tendsto_periodicPairedSoftUnionMask_amplitude {ι : Type*} {K : Finset ℤ}
    (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ) (z : Phase)
    (hk : z.1 ∈ K) (hH : (H z.1).Nonempty) :
    Tendsto (fun n : ℕ => periodicPairedSoftUnionMask K H ρ (n : ℝ) L z) atTop (𝓝 1) := by
  let b (j : ι × Bool) := Real.exp (-(ρ z.1 j.1 (z.2.1, if j.2 then -z.2.2 else z.2.2) / L))
  let B := ∑ j ∈ (H z.1).product (Finset.univ : Finset Bool), b j
  obtain ⟨j, hj⟩ := hH
  have hj' : (j, false) ∈ (H z.1).product (Finset.univ : Finset Bool) :=
    Finset.mem_product.mpr ⟨hj, Finset.mem_univ false⟩
  have hpositivity : 0 < b (j, false) := Real.exp_pos _
  have hB : 0 < B := hpositivity.trans_le (Finset.single_le_sum (f := b) (fun _ _ => Real.exp_nonneg _) hj')
  have htop : Tendsto (fun n : ℕ => (n : ℝ) * B) atTop atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (R / B)] with n hn
    exact (div_le_iff₀ hB).mp hn
  have hlim : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * B))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp htop
  simpa only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_pos hk, softUnionMask,
    B, b, Finset.mul_sum, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

private theorem integrable_sq_periodicMask_deficit (g : PeriodicMultiscaleL2) (a : Phase → ℝ)
    (ha : Measurable a) (hb : ∀ z, 0 ≤ a z ∧ a z ≤ 1) :
    Integrable (fun z => (1 - a z) ^ 2 * ‖g z‖ ^ 2) periodicMultiscaleMeasure := by
  have hg := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  refine hg.mono' (((measurable_const.sub ha).pow_const 2).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr (hb z).2) (sub_le_self _ (hb z).1) 2

set_option maxHeartbeats 750000 in
/-- One amplitude works for every member of a finite family supported on
    the covered shells. The bounds persist under extensions of the hull. -/
theorem exists_pairedSoftUnion_amplitude_for_finite_supported_coefficients {ι α : Type*}
    (K : Finset ℤ) (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ)
    (hρ : ∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) (hH : ∀ k ∈ K, (H k).Nonempty)
    (J : Finset α) (g : α → PeriodicMultiscaleL2)
    (hg : ∀ i ∈ J, ∀ᵐ z ∂periodicMultiscaleMeasure, z.1 ∉ K → g i z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ (K' : Finset ℤ), K ⊆ K' → ∀ (H' : ℤ → Finset ι),
      (∀ k ∈ K, H k ⊆ H' k) → (∀ k ∈ K', ∀ j ∈ H' k, Measurable (ρ k j)) →
      ∀ A' : ℝ, A ≤ A' → ∀ i ∈ J,
      (∫ z, (1 - periodicPairedSoftUnionMask K' H' ρ A' L z) ^ 2 * ‖g i z‖ ^ 2 ∂periodicMultiscaleMeasure) ≤ ε := by
  let a (n : ℕ) := periodicPairedSoftUnionMask K H ρ (n : ℝ) L
  have ha (n : ℕ) : Measurable (a n) := periodicPairedSoftUnionMask_measurable K H ρ n L hρ
  have hb (n : ℕ) (z : Phase) : 0 ≤ a n z ∧ a n z ≤ 1 :=
    periodicPairedSoftUnionMask_bounds K H ρ (L := L) (Nat.cast_nonneg n) z
  have ht (i : α) (hi : i ∈ J) : ∀ᶠ n in atTop,
      (∫ z, (1 - a n z) ^ 2 * ‖g i z‖ ^ 2 ∂periodicMultiscaleMeasure) < ε := by
    have hlim : ∀ᵐ z ∂periodicMultiscaleMeasure, g i z = 0 ∨ Tendsto (fun n => a n z) atTop (𝓝 1) := by
      filter_upwards [hg i hi] with z hz
      by_cases hk : z.1 ∈ K
      · exact Or.inr (tendsto_periodicPairedSoftUnionMask_amplitude H ρ L z hk (hH z.1 hk))
      · exact Or.inl (hz hk)
    exact (tendsto_integral_sq_mask_deficit (g i) a ha (fun n z => (hb n z).1) (fun n z => (hb n z).2) hlim)
      (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := ((Finset.eventually_all J).mpr ht).exists
  refine ⟨n, Nat.cast_nonneg n, ?_⟩
  intro K' hK H' hH' hρ' A' hA' i hi
  let a' := periodicPairedSoftUnionMask K' H' ρ A' L
  have hA₀ : 0 ≤ A' := (Nat.cast_nonneg n).trans hA'
  have ha' := periodicPairedSoftUnionMask_measurable K' H' ρ A' L hρ'
  have hb' := periodicPairedSoftUnionMask_bounds K' H' ρ (L := L) hA₀
  refine (integral_mono (integrable_sq_periodicMask_deficit (g i) a' ha' hb')
    (integrable_sq_periodicMask_deficit (g i) (a n) (ha n) (hb n)) ?_).trans (hn i hi).le
  intro z
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (hb' z).2)
    (sub_le_sub_left (periodicPairedSoftUnionMask_le_of_subset hK hH' ρ (Nat.cast_nonneg n) hA' L z) 1) 2)
    (sq_nonneg _)

/-- Coefficient power on inactive shells remains in the deficit for every
    choice of the active mask. -/
theorem le_integral_sq_periodicMask_deficit_of_inactive_shells (K : Finset ℤ) (g : PeriodicMultiscaleL2)
    (a : Phase → ℝ) (ha : Measurable a) (hb : ∀ z, 0 ≤ a z ∧ a z ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) :
    (∫ z in {z : Phase | z.1 ∉ K}, ‖g z‖ ^ 2 ∂periodicMultiscaleMeasure) ≤
      ∫ z, (1 - a z) ^ 2 * ‖g z‖ ^ 2 ∂periodicMultiscaleMeasure := by
  let U : Set Phase := {z | z.1 ∉ K}
  let W (z : Phase) := (1 - a z) ^ 2 * ‖g z‖ ^ 2
  have hU : MeasurableSet U := (K.finite_toSet.measurableSet.preimage measurable_fst).compl
  have hW := integrable_sq_periodicMask_deficit g a ha hb
  have hEq : (∫ z in U, ‖g z‖ ^ 2 ∂periodicMultiscaleMeasure) = ∫ z in U, W z ∂periodicMultiscaleMeasure := by
    refine setIntegral_congr_fun hU fun z hz => ?_
    simp only [W, haK z.1 hz z.2, sub_zero, one_pow, one_mul]
  rw [hEq, ← integral_add_compl hU hW]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- At large amplitude the deficit converges to the coefficient power on
    the inactive shells of the fixed hull. -/
theorem tendsto_periodicPairedSoftUnionMask_deficit_inactive {ι : Type*}
    (K : Finset ℤ) (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ)
    (hρ : ∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) (hH : ∀ k ∈ K, (H k).Nonempty)
    (g : PeriodicMultiscaleL2) :
    Tendsto (fun n : ℕ => ∫ z, (1 - periodicPairedSoftUnionMask K H ρ (n : ℝ) L z) ^ 2 *
      ‖g z‖ ^ 2 ∂periodicMultiscaleMeasure) atTop
      (𝓝 (∫ z in {z : Phase | z.1 ∉ K}, ‖g z‖ ^ 2 ∂periodicMultiscaleMeasure)) := by
  let U := {z : Phase | z.1 ∉ K}
  let a (n : ℕ) := periodicPairedSoftUnionMask K H ρ (n : ℝ) L
  have hU : MeasurableSet U := (K.finite_toSet.measurableSet.preimage measurable_fst).compl
  change Tendsto (fun n : ℕ => ∫ z, (1 - a n z) ^ 2 * ‖g z‖ ^ 2 ∂periodicMultiscaleMeasure)
    atTop (𝓝 (∫ z in U, ‖g z‖ ^ 2 ∂periodicMultiscaleMeasure))
  rw [← integral_indicator hU]
  have hg : Integrable (fun z => ‖g z‖ ^ 2) periodicMultiscaleMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have ha (n : ℕ) : Measurable (a n) := periodicPairedSoftUnionMask_measurable K H ρ n L hρ
  have hbound (n : ℕ) (z : Phase) : 0 ≤ a n z ∧ a n z ≤ 1 :=
    periodicPairedSoftUnionMask_bounds K H ρ (L := L) (Nat.cast_nonneg n) z
  apply tendsto_integral_of_dominated_convergence (fun z => ‖g z‖ ^ 2)
  · exact fun n => ((measurable_const.sub (ha n)).pow_const 2).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · exact hg
  · intro n
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr (hbound n z).2)
      (sub_le_self _ (hbound n z).1) 2
  · filter_upwards with z
    by_cases hk : z.1 ∈ K
    · have hz : z ∉ U := fun hz => hz hk
      rw [indicator_of_notMem hz]
      have ht := tendsto_periodicPairedSoftUnionMask_amplitude H ρ L z hk (hH z.1 hk)
      simpa [a] using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).pow 2).mul_const (‖g z‖ ^ 2)
    · have hz : z ∈ U := hk
      rw [indicator_of_mem hz]
      simp only [a, periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk, sub_zero, one_pow, one_mul]
      exact tendsto_const_nhds

/-- A persistent retention failure in a finite packet family has an
    inactive-shell witness at the same deficit threshold. -/
theorem exists_inactive_power_ge_of_periodicPairedSoftUnion_deficit {ι α : Type*}
    (K : Finset ℤ) (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ)
    (hρ : ∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) (hH : ∀ k ∈ K, (H k).Nonempty)
    (J : Finset α) (g : α → Fin 3 → PeriodicMultiscaleL2) {threshold : ℝ}
    (hfail : ∀ᶠ n : ℕ in atTop, ∃ j ∈ J,
      threshold < 16 * (∑ i : Fin 3, ∫ z,
        (1 - periodicPairedSoftUnionMask K H ρ (n : ℝ) L z) ^ 2 * ‖g j i z‖ ^ 2
        ∂periodicMultiscaleMeasure)) :
    ∃ j ∈ J, threshold ≤ 16 * (∑ i : Fin 3,
      ∫ z in {z : Phase | z.1 ∉ K}, ‖g j i z‖ ^ 2 ∂periodicMultiscaleMeasure) := by
  classical
  by_contra! hsmall
  have ht (j : α) (hj : j ∈ J) : ∀ᶠ n : ℕ in atTop,
      16 * (∑ i : Fin 3, ∫ z, (1 - periodicPairedSoftUnionMask K H ρ (n : ℝ) L z) ^ 2 *
        ‖g j i z‖ ^ 2 ∂periodicMultiscaleMeasure) < threshold :=
    (tendsto_order.mp ((tendsto_finset_sum Finset.univ fun i _ =>
      tendsto_periodicPairedSoftUnionMask_deficit_inactive K H ρ L hρ hH (g j i)).const_mul 16)).2
      threshold (hsmall j hj)
  obtain ⟨n, ⟨j, hj, hbad⟩, hok⟩ := (hfail.and ((Finset.eventually_all J).mpr ht)).exists
  exact (not_lt_of_gt (hok j hj)) hbad

end NavierStokes
