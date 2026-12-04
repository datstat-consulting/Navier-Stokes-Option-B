import GalerkinCompactness

/-!
# Polynomial Fourier weights for the Galerkin evolution

The weighted convection estimate assigns the output weight to either input.
Only one weighted factor is needed, so a bound on the ordinary Fourier mass
controls the time scale for propagating every higher weight.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace NavierStokes

noncomputable def waveSize (k : WaveVector) : ℝ := ∑ i : Fin 3, |(k i : ℝ)|

theorem waveSize_nonneg (k : WaveVector) : 0 ≤ waveSize k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem waveSize_add_le (k l : WaveVector) : waveSize (k + l) ≤ waveSize k + waveSize l := by
  simp only [waveSize, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (k i : ℝ) (l i : ℝ)

noncomputable def waveWeight (p : ℕ) (k : WaveVector) : ℝ := (1 + waveSize k) ^ p

theorem waveWeight_nonneg (p : ℕ) (k : WaveVector) : 0 ≤ waveWeight p k :=
  pow_nonneg (add_nonneg zero_le_one (waveSize_nonneg k)) _

theorem wave_coordinate_pow_le_waveWeight (p : ℕ) (k : WaveVector) (i : Fin 3) :
    |(k i : ℝ)| ^ p ≤ waveWeight p k := by
  apply pow_le_pow_left₀ (abs_nonneg _) ?_ _
  exact (Finset.single_le_sum (fun j _ => abs_nonneg (k j : ℝ)) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem waveWeight_add_le (p : ℕ) (k l : WaveVector) :
    waveWeight p (k + l) ≤ (2 : ℝ) ^ p * (waveWeight p k + waveWeight p l) := by
  let x := 1 + waveSize k
  let y := 1 + waveSize l
  have hx : 0 ≤ x := add_nonneg zero_le_one (waveSize_nonneg k)
  have hy : 0 ≤ y := add_nonneg zero_le_one (waveSize_nonneg l)
  have hsum : 1 + waveSize (k + l) ≤ 2 * max x y := by
    dsimp [x, y]
    linarith [waveSize_add_le k l, le_max_left (1 + waveSize k) (1 + waveSize l),
      le_max_right (1 + waveSize k) (1 + waveSize l)]
  have hmax : (max x y) ^ p ≤ x ^ p + y ^ p := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg hx _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hy _)
  calc
    _ ≤ (2 * max x y) ^ p := pow_le_pow_left₀ (add_nonneg zero_le_one (waveSize_nonneg _)) hsum _
    _ = (2 : ℝ) ^ p * (max x y) ^ p := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

noncomputable def weightedModeMass (p : ℕ) (S : Finset WaveVector) (a : ModeState S) : ℝ :=
  ∑ k ∈ S, waveWeight p k * ‖modeValue S a k‖

theorem weightedModeMass_nonneg (p : ℕ) {S : Finset WaveVector} (a : ModeState S) :
    0 ≤ weightedModeMass p S a :=
  Finset.sum_nonneg fun k _ => mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _)

theorem continuous_weightedModeMass (p : ℕ) (S : Finset WaveVector) :
    Continuous (weightedModeMass p S) :=
  continuous_finset_sum S fun k _ => continuous_const.mul (smooth_modeValue (S := S) k).continuous.norm

private noncomputable def weightedModes (p : ℕ) {S : Finset WaveVector} (a : ModeState S) : ModeState S :=
  fun k => waveWeight p k • a k

private theorem norm_modeValue_weightedModes (p : ℕ) {S : Finset WaveVector} (a : ModeState S) (k : WaveVector) :
    ‖modeValue S (weightedModes p a) k‖ = waveWeight p k * ‖modeValue S a k‖ := by
  classical
  by_cases hk : k ∈ S
  · rw [modeValue_of_mem _ hk, modeValue_of_mem _ hk]
    change ‖waveWeight p k • a ⟨k, hk⟩‖ = _
    rw [norm_real_smul_complexVelocity, abs_of_nonneg (waveWeight_nonneg p k)]
  · simp [hk]

private theorem modeMass_weightedModes (p : ℕ) {S : Finset WaveVector} (a : ModeState S) :
    modeMass S (weightedModes p a) = weightedModeMass p S a := by
  simp only [modeMass, weightedModeMass, norm_modeValue_weightedModes]

theorem sum_weight_norm_modeValue_le (p : ℕ) {S : Finset WaveVector} (a : ModeState S) (Q : Finset WaveVector) :
    (∑ k ∈ Q, waveWeight p k * ‖modeValue S a k‖) ≤ weightedModeMass p S a := by
  simpa only [norm_modeValue_weightedModes, modeMass_weightedModes] using
    (sum_norm_modeValue_le_modeMass (weightedModes p a) Q)

/-- The output weight can be assigned to either factor of a convolution. -/
theorem convolution_weightedModeMass_le (p : ℕ) (S : Finset WaveVector) (a b : ModeState S) :
    (∑ k ∈ S, ∑ l ∈ S, waveWeight p k * (‖modeValue S a l‖ * ‖modeValue S b (k - l)‖)) ≤
      (2 : ℝ) ^ p * (weightedModeMass p S a * modeMass S b + modeMass S a * weightedModeMass p S b) := by
  have h₁ : (∑ k ∈ S, ∑ l ∈ S, (waveWeight p l * ‖modeValue S a l‖) * ‖modeValue S b (k - l)‖) ≤
      weightedModeMass p S a * modeMass S b := by
    simpa only [norm_modeValue_weightedModes, modeMass_weightedModes] using
      convolution_modeMass_le S (weightedModes p a) b
  have h₂ : (∑ k ∈ S, ∑ l ∈ S, ‖modeValue S a l‖ * (waveWeight p (k - l) * ‖modeValue S b (k - l)‖)) ≤
      modeMass S a * weightedModeMass p S b := by
    simpa only [norm_modeValue_weightedModes, modeMass_weightedModes] using
      convolution_modeMass_le S a (weightedModes p b)
  calc
    _ ≤ ∑ k ∈ S, ∑ l ∈ S, (2 : ℝ) ^ p *
        ((waveWeight p l * ‖modeValue S a l‖) * ‖modeValue S b (k - l)‖ +
          ‖modeValue S a l‖ * (waveWeight p (k - l) * ‖modeValue S b (k - l)‖)) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      have h := waveWeight_add_le p l (k - l)
      rw [show l + (k - l) = k by abel] at h
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)

theorem heated_projectedConvection_weighted_mass_le {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (p : ℕ) (S : Finset WaveVector) (a b : ModeState S) :
    (∑ k ∈ S, waveWeight p k * ‖heatFactor ν t k • projectedConvection S a b k‖) ≤
      (12 / Real.sqrt (ν * t)) * ((2 : ℝ) ^ p *
        (weightedModeMass p S a * modeMass S b + modeMass S a * weightedModeMass p S b)) := by
  calc
    _ ≤ ∑ k ∈ S, waveWeight p k * ((12 / Real.sqrt (ν * t)) *
        ∑ l ∈ S, ‖modeValue S a l‖ * ‖modeValue S b (k - l)‖) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (heated_projectedConvection_le hν ht S a b k) (waveWeight_nonneg p k)
    _ = (12 / Real.sqrt (ν * t)) *
        ∑ k ∈ S, ∑ l ∈ S, waveWeight p k * (‖modeValue S a l‖ * ‖modeValue S b (k - l)‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (convolution_weightedModeMass_le p S a b) (by positivity)

/-- The integral estimate is linear in the upper bound for the weighted mass. -/
theorem galerkin_weightedModeMass_le {ν t B L : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (p : ℕ) (hν : 0 < ν) (ht : 0 ≤ t) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (galerkinRhs ν S (a s)) s)
    (hbound : ∀ s ∈ Icc 0 t, modeMass S (a s) ≤ B)
    (hweighted : ∀ s ∈ Icc 0 t, weightedModeMass p S (a s) ≤ L) :
    weightedModeMass p S (a t) ≤ weightedModeMass p S (a 0) +
      (48 * (2 : ℝ) ^ p * B / Real.sqrt ν) * Real.sqrt t * L := by
  let C := 24 * (2 : ℝ) ^ p * B * L / Real.sqrt ν
  calc
    _ ≤ weightedModeMass p S (a 0) + ∫ s in 0..t, C * (Real.sqrt (t - s))⁻¹ := by
      refine galerkin_weighted_sum_modes_le (waveWeight p) (fun k _ => waveWeight_nonneg p k)
        hν.le ht (fun _ hk => hk) ha ((intervalIntegrable_inv_sqrt_sub ht).const_mul C) ?_
      intro s hs
      have hst := sub_pos.mpr hs.2
      have hss : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
      have hb := hbound s hss
      have hw := hweighted s hss
      refine (heated_projectedConvection_weighted_mass_le hν hst p S (a s) (a s)).trans ?_
      calc
        _ ≤ (12 / Real.sqrt (ν * (t - s))) * ((2 : ℝ) ^ p * (L * B + B * L)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (mul_le_mul hw hb (modeMass_nonneg _) hL)
            (mul_le_mul hb hw (weightedModeMass_nonneg p _) hB)
        _ = _ := by
          simp only [C, Real.sqrt_mul hν.le, div_eq_mul_inv, mul_inv_rev]
          ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub ht]; dsimp [C]; ring

private theorem weightedModeMass_le_double_on_interval {ν B T u v : ℝ} {S : Finset WaveVector}
    {a : ℝ → ModeState S} (p : ℕ) (hν : 0 < ν) (hB : 0 ≤ B)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T)
    (hsmall : (48 * (2 : ℝ) ^ p * B / Real.sqrt ν) * Real.sqrt (v - u) ≤ 1 / 2)
    (ha : ∀ s ∈ Icc 0 T, HasDerivAt a (galerkinRhs ν S (a s)) s)
    (hbound : ∀ s ∈ Icc 0 T, modeMass S (a s) ≤ B) :
    weightedModeMass p S (a v) ≤ 2 * weightedModeMass p S (a u) := by
  let W s := weightedModeMass p S (a s)
  have hsub : Icc u v ⊆ Icc 0 T := fun _ hs => ⟨hu.trans hs.1, hs.2.trans hv⟩
  have hW : ContinuousOn W (Icc u v) := (continuous_weightedModeMass p S).comp_continuousOn
    (fun s hs => (ha s (hsub hs)).continuousAt.continuousWithinAt)
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, le_rfl, huv⟩ hW
  have hmax' : ∀ s ∈ Icc u v, W s ≤ W r := isMaxOn_iff.mp hmax
  have hx (s : ℝ) (hs : s ∈ Icc 0 (r - u)) : u + s ∈ Icc u v :=
    ⟨by linarith [hs.1], by linarith [hs.2, hr.2]⟩
  let b s := a (u + s)
  have hshort := galerkin_weightedModeMass_le (a := b) p hν (sub_nonneg.mpr hr.1) hB
    (weightedModeMass_nonneg p (a r))
    (fun s hs => (ha (u + s) (hsub (hx s hs))).comp_const_add u s)
    (fun s hs => hbound (u + s) (hsub (hx s hs)))
    (fun s hs => hmax' (u + s) (hx s hs))
  have hr' : W r ≤ W u + (48 * (2 : ℝ) ^ p * B / Real.sqrt ν) * Real.sqrt (r - u) * W r := by
    dsimp only [b] at hshort
    simpa only [show u + (r - u) = r by ring, add_zero] using hshort
  have hC : 0 ≤ 48 * (2 : ℝ) ^ p * B / Real.sqrt ν := by positivity
  have hc := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right hr.2 u)) hC).trans hsmall
  have hr'' := hr'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (weightedModeMass_nonneg p (a r))))
  have hv' := hmax' v ⟨huv, le_rfl⟩
  change W v ≤ 2 * W u
  linarith

/-- Every polynomial mass at time zero controls the same mass on the common
Galerkin lifespan. The constant is independent of the cutoff. -/
theorem uniform_weighted_galerkin_mass {ν B T : ℝ} (p : ℕ) (hν : 0 < ν) (hB : 0 ≤ B) :
    ∃ K ≥ (0 : ℝ), ∀ (S : Finset WaveVector) (a : ℝ → ModeState S),
      (∀ s ∈ Icc 0 T, HasDerivAt a (galerkinRhs ν S (a s)) s) →
      (∀ s ∈ Icc 0 T, modeMass S (a s) ≤ B) →
      ∀ t ∈ Icc 0 T, weightedModeMass p S (a t) ≤ K * weightedModeMass p S (a 0) := by
  let C := 48 * (2 : ℝ) ^ p * B / Real.sqrt ν
  let r := (1 / 2 : ℝ) / (C + 1)
  let δ := r ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCp : 0 < C + 1 := by linarith
  have hr : 0 < r := div_pos (by norm_num) hCp
  have hδ : 0 < δ := sq_pos_of_pos hr
  have hshort : C * Real.sqrt δ ≤ 1 / 2 := by
    rw [show Real.sqrt δ = r from Real.sqrt_sq hr.le]
    calc
      C * r ≤ (C + 1) * r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le
      _ = _ := by dsimp only [r]; field_simp
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hTn := (div_lt_iff₀ hδ).mp hN
  refine ⟨(2 : ℝ) ^ N, by positivity, fun S a ha hb => ?_⟩
  let W s := weightedModeMass p S (a s)
  have hW0 : 0 ≤ W 0 := weightedModeMass_nonneg p _
  have hstep (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ (n : ℝ) * δ → W t ≤ (2 : ℝ) ^ n * W 0 := by
    induction n with
    | zero =>
      intro t ht hn
      have ht0 : t = 0 := le_antisymm (by simpa only [Nat.cast_zero, zero_mul] using hn) ht.1
      simp [ht0]
    | succ n ih =>
      intro t ht hn
      let u := (n : ℝ) * δ
      by_cases htu : t ≤ u
      · exact (ih t ht htu).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hW0)
      have hut : u ≤ t := le_of_not_ge htu
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have hlen : t - u ≤ δ := by
        rw [Nat.cast_succ, add_mul, one_mul] at hn
        dsimp only [u]
        linarith
      have he := weightedModeMass_le_double_on_interval p hν hB hu hut ht.2
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen) hC).trans hshort) ha hb
      calc
        W t ≤ 2 * W u := he
        _ ≤ 2 * ((2 : ℝ) ^ n * W 0) :=
          mul_le_mul_of_nonneg_left (ih u ⟨hu, hut.trans ht.2⟩ le_rfl) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  exact fun t ht => hstep N t ht (ht.2.trans hTn.le)

/-- The bound for a polynomial moment survives convergence at each individual mode. -/
theorem weighted_mass_le_of_galerkin_limit (p : ℕ) {K : ℝ}
    {S : ℕ → Finset WaveVector} {a : (n : ℕ) → ModeState (S n)} {c : WaveVector → ComplexVelocity}
    (hlim : ∀ k, Tendsto (fun n => modeValue (S n) (a n) k) atTop (𝓝 (c k)))
    (hbound : ∀ n, weightedModeMass p (S n) (a n) ≤ K) :
    Summable (fun k => waveWeight p k * ‖c k‖) ∧ (∑' k, waveWeight p k * ‖c k‖) ≤ K := by
  have hsum (Q : Finset WaveVector) : (∑ k ∈ Q, waveWeight p k * ‖c k‖) ≤ K := by
    refine le_of_tendsto' (tendsto_finset_sum Q fun k _ => tendsto_const_nhds.mul (hlim k).norm) ?_
    exact fun n => (sum_weight_norm_modeValue_le p (a n) Q).trans (hbound n)
  have hnonneg (k : WaveVector) : 0 ≤ waveWeight p k * ‖c k‖ :=
    mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _)
  exact ⟨summable_of_sum_le hnonneg hsum, Real.tsum_le_of_sum_le hnonneg hsum⟩

end NavierStokes
