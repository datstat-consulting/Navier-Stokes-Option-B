import GalerkinCompactness

/-!
# Fourier tails of the Galerkin trajectories

At high output frequencies the heat flow absorbs an additional half
derivative. The resulting time kernel is still integrable, which bounds the
Fourier tails uniformly in the Galerkin cutoff.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace NavierStokes

private theorem rpow_three_quarters_mul_exp_neg_le_one {r : ℝ} (hr : 0 ≤ r) :
    r ^ (3 / 4 : ℝ) * Real.exp (-r) ≤ 1 := by
  have h : r ^ (3 / 4 : ℝ) ≤ r + 1 := by
    by_cases h₁ : 1 ≤ r
    · exact (Real.rpow_le_self_of_one_le h₁ (by norm_num)).trans (le_add_of_nonneg_right zero_le_one)
    · exact ((Real.rpow_le_rpow hr (le_of_not_ge h₁) (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans_eq
        (Real.one_rpow _)).trans (le_add_of_nonneg_left hr)
  have he := mul_le_mul_of_nonneg_right (h.trans (Real.add_one_le_exp r)) (Real.exp_pos (-r)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he

theorem heatFactor_mul_wave_high_le {ν t R : ℝ} (hν : 0 < ν) (ht : 0 < t) (hR : 0 < R)
    (k : WaveVector) (hk : R ≤ 2 * Real.pi * Real.sqrt (waveLengthSq k)) :
    heatFactor ν t k * (2 * Real.pi * Real.sqrt (waveLengthSq k)) ≤
      (Real.sqrt R * ν ^ (3 / 4 : ℝ))⁻¹ * t ^ (-(3 / 4 : ℝ)) := by
  let w := 2 * Real.pi * Real.sqrt (waveLengthSq k)
  let a := ν * t
  let r := a * w ^ 2
  have hw : 0 < w := hR.trans_le hk
  have ha : 0 < a := mul_pos hν ht
  have hr : 0 ≤ r := mul_nonneg ha.le (sq_nonneg w)
  have hw_sq : w ^ 2 = (2 * Real.pi) ^ 2 * waveLengthSq k := by
    calc
      w ^ 2 = (2 * Real.pi) ^ 2 * (Real.sqrt (waveLengthSq k)) ^ 2 := mul_pow _ _ _
      _ = _ := by rw [Real.sq_sqrt (waveLengthSq_nonneg k)]
  have hh : heatFactor ν t k = Real.exp (-r) := by
    unfold heatFactor viscousRate
    congr 1
    dsimp only [r, a]
    rw [hw_sq]
    ring
  have hpow : r ^ (3 / 4 : ℝ) = a ^ (3 / 4 : ℝ) * (w * Real.sqrt w) := by
    dsimp only [r]
    rw [Real.mul_rpow ha.le (sq_nonneg w), ← Real.rpow_natCast w 2, ← Real.rpow_mul hw.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hw, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hbound : heatFactor ν t k * w ≤ (Real.sqrt R * a ^ (3 / 4 : ℝ))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hR) (Real.rpow_pos_of_pos ha _)), hh]
    calc
      Real.exp (-r) * w * (Real.sqrt R * a ^ (3 / 4 : ℝ)) ≤
          Real.exp (-r) * w * (Real.sqrt w * a ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk)
          (Real.rpow_nonneg ha.le _)) (mul_nonneg (Real.exp_pos _).le hw.le)
      _ = r ^ (3 / 4 : ℝ) * Real.exp (-r) := by rw [hpow]; ring
      _ ≤ 1 := rpow_three_quarters_mul_exp_neg_le_one hr
  refine hbound.trans_eq ?_
  rw [show a ^ (3 / 4 : ℝ) = ν ^ (3 / 4 : ℝ) * t ^ (3 / 4 : ℝ) from Real.mul_rpow hν.le ht.le,
    Real.rpow_neg ht.le, ← mul_assoc, mul_inv_rev, mul_comm]

private theorem intervalIntegrable_rpow_neg_sub {p t : ℝ} (hp : p < 1) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => (t - s) ^ (-p)) volume 0 t := by
  rcases ht.eq_or_lt with rfl | h
  · exact IntervalIntegrable.refl
  have hp' : IntervalIntegrable (fun s => s ^ (-p)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h.le).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff h).mpr (by linarith))
  simpa only [sub_self, sub_zero] using (hp'.comp_sub_left t).symm

private theorem integral_rpow_neg_sub {p t : ℝ} (hp : p < 1) :
    (∫ s in 0..t, (t - s) ^ (-p)) = t ^ (1 - p) / (1 - p) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ (-p)) t, sub_self, sub_zero,
    integral_rpow (Or.inl (show -1 < -p by linarith)), show -p + 1 = 1 - p by ring,
    Real.zero_rpow (show 1 - p ≠ 0 by linarith), sub_zero]

theorem heated_projectedConvection_tail_mass_le {ν t R : ℝ} {S P : Finset WaveVector}
    (hν : 0 < ν) (ht : 0 < t) (hR : 0 < R) (hP : P ⊆ S)
    (hhigh : ∀ k ∈ P, R ≤ 2 * Real.pi * Real.sqrt (waveLengthSq k)) (a b : ModeState S) :
    (∑ k ∈ P, ‖heatFactor ν t k • projectedConvection S a b k‖) ≤
      (12 * ((Real.sqrt R * ν ^ (3 / 4 : ℝ))⁻¹ * t ^ (-(3 / 4 : ℝ)))) *
        (modeMass S a * modeMass S b) := by
  let C := 12 * ((Real.sqrt R * ν ^ (3 / 4 : ℝ))⁻¹ * t ^ (-(3 / 4 : ℝ)))
  let J k := ∑ l ∈ S, ‖modeValue S a l‖ * ‖modeValue S b (k - l)‖
  have hJ (k : WaveVector) : 0 ≤ J k := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ∑ k ∈ P, C * J k := by
      apply Finset.sum_le_sum
      intro k hk
      have hh : 0 ≤ heatFactor ν t k := (Real.exp_pos _).le
      rw [norm_real_smul_complexVelocity, abs_of_nonneg hh]
      calc
        _ ≤ heatFactor ν t k * (4 * ‖convectiveCoefficient S a b k‖) :=
          mul_le_mul_of_nonneg_left (norm_lerayMode_le k _) hh
        _ ≤ heatFactor ν t k * (4 * (3 * (2 * Real.pi * Real.sqrt (waveLengthSq k)) * J k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_convectiveCoefficient_le S a b k) (by norm_num)) hh
        _ = 12 * (heatFactor ν t k * (2 * Real.pi * Real.sqrt (waveLengthSq k))) * J k := by ring
        _ ≤ C * J k := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (heatFactor_mul_wave_high_le hν ht hR k (hhigh k hk)) (by norm_num)) (hJ k)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hP (fun k _ _ => hJ k)).trans (convolution_modeMass_le S a b))
        (by dsimp [C]; positivity)

/-- The high modes gain a cutoff-independent factor of `R⁻¹/²` in Duhamel's formula. -/
theorem galerkin_tail_mass_le {ν t M R : ℝ} {S P : Finset WaveVector} {a : ℝ → ModeState S}
    (hν : 0 < ν) (ht : 0 ≤ t) (hM : 0 ≤ M) (hR : 0 < R) (hP : P ⊆ S)
    (hhigh : ∀ k ∈ P, R ≤ 2 * Real.pi * Real.sqrt (waveLengthSq k))
    (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (galerkinRhs ν S (a s)) s)
    (hbound : ∀ s ∈ Icc 0 t, modeMass S (a s) ≤ M) :
    (∑ k ∈ P, ‖modeValue S (a t) k‖) ≤ (∑ k ∈ P, ‖modeValue S (a 0) k‖) +
      48 * M ^ 2 * t ^ (1 / 4 : ℝ) / (Real.sqrt R * ν ^ (3 / 4 : ℝ)) := by
  let C := 12 * M ^ 2 / (Real.sqrt R * ν ^ (3 / 4 : ℝ))
  calc
    _ ≤ (∑ k ∈ P, ‖modeValue S (a 0) k‖) + ∫ s in 0..t, C * (t - s) ^ (-(3 / 4 : ℝ)) := by
      refine galerkin_sum_modes_le hν.le ht hP ha
        ((intervalIntegrable_rpow_neg_sub (by norm_num : (3 / 4 : ℝ) < 1) ht).const_mul C) ?_
      intro s hs
      have hm := hbound s ⟨hs.1.le, hs.2.le⟩
      have hst : 0 < t - s := sub_pos.mpr hs.2
      refine (heated_projectedConvection_tail_mass_le hν hst hR hP hhigh (a s) (a s)).trans ?_
      calc
        _ ≤ (12 * ((Real.sqrt R * ν ^ (3 / 4 : ℝ))⁻¹ * (t - s) ^ (-(3 / 4 : ℝ)))) * M ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hm hm (modeMass_nonneg _) hM) (by positivity)
        _ = _ := by dsimp [C]; ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow_neg_sub (by norm_num : (3 / 4 : ℝ) < 1),
        show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
      dsimp [C]
      ring

noncomputable def waveBox (N : ℕ) : Finset WaveVector :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ))

theorem mem_waveBox {k : WaveVector} {N : ℕ} :
    k ∈ waveBox N ↔ ∀ i : Fin 3, |(k i : ℝ)| ≤ (N : ℝ) := by
  rw [waveBox, Fintype.mem_piFinset]
  constructor
  · intro h i
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (h i)
    exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  · intro h i
    obtain ⟨hl, hu⟩ := abs_le.mp (h i)
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem eventually_mem_waveBox (k : WaveVector) : ∀ᶠ N in atTop, k ∈ waveBox N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (waveLengthSq k))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact mem_waveBox.mpr fun i => (wave_coordinate_le k i).trans (hN.le.trans (by exact_mod_cast hn))

private theorem exists_finite_low_modes (R : ℝ) :
    ∃ Q : Finset WaveVector, ∀ k ∉ Q, R ≤ 2 * Real.pi * Real.sqrt (waveLengthSq k) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (R / (2 * Real.pi))
  refine ⟨waveBox N, fun k hk => ?_⟩
  by_contra! hhigh
  have hp : 0 < 2 * Real.pi := by positivity
  have hs : Real.sqrt (waveLengthSq k) ≤ (N : ℝ) := by
    apply le_of_lt
    exact lt_of_mul_lt_mul_left (hhigh.trans ((div_lt_iff₀ hp).mp hN |>.trans_eq (mul_comm _ _))) hp.le
  exact hk (mem_waveBox.mpr fun i => (wave_coordinate_le k i).trans hs)

theorem exists_finite_small_mass_tails {c : WaveVector → ComplexVelocity}
    (hc : Summable (fun k => ‖c k‖)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Finset WaveVector, ∀ P : Finset WaveVector, Disjoint P Q → (∑ k ∈ P, ‖c k‖) ≤ ε := by
  classical
  let m := ∑' k, ‖c k‖
  have ht : Tendsto (fun Q : Finset WaveVector => ∑ k ∈ Q, ‖c k‖) atTop (𝓝 m) := hc.hasSum
  obtain ⟨Q, hQ⟩ := (ht.eventually (eventually_gt_nhds (sub_lt_self m hε))).exists
  refine ⟨Q, fun P hP => ?_⟩
  have hm := hc.sum_le_tsum (P ∪ Q) (fun k _ => norm_nonneg (c k))
  change (∑ k ∈ P ∪ Q, ‖c k‖) ≤ m at hm
  rw [Finset.sum_union hP] at hm
  linarith

/-- A common summable initial profile gives uniformly small tails on the entire time interval. -/
theorem galerkin_uniform_mass_tails {ν M T : ℝ} {c : WaveVector → ComplexVelocity}
    (hν : 0 < ν) (hM : 0 ≤ M) (hT : 0 ≤ T) (hc : Summable (fun k => ‖c k‖))
    (S : ℕ → Finset WaveVector) (a : (n : ℕ) → ℝ → ModeState (S n))
    (hini : ∀ n (k : {k // k ∈ S n}), a n 0 k = c k)
    (ha : ∀ n t, t ∈ Icc 0 T → HasDerivAt (a n) (galerkinRhs ν (S n) (a n t)) t)
    (hbound : ∀ n t, t ∈ Icc 0 T → modeMass (S n) (a n t) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Finset WaveVector, ∀ (n : ℕ) (t : Icc (0 : ℝ) T) (P : Finset WaveVector),
      Disjoint P Q → (∑ k ∈ P, ‖modeValue (S n) (a n t) k‖) ≤ ε := by
  classical
  let D := 48 * M ^ 2 * T ^ (1 / 4 : ℝ) / ν ^ (3 / 4 : ℝ)
  let r := 2 * (D + 1) / ε
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨Q₁, hQ₁⟩ := exists_finite_small_mass_tails hc (half_pos hε)
  obtain ⟨Q₂, hQ₂⟩ := exists_finite_low_modes (r ^ 2)
  refine ⟨Q₁ ∪ Q₂, fun n t P hP => ?_⟩
  rw [sum_norm_modeValue_eq_inter]
  have hd₁ : Disjoint (P ∩ S n) Q₁ :=
    hP.mono Finset.inter_subset_left Finset.subset_union_left
  have hd₂ : Disjoint (P ∩ S n) Q₂ :=
    hP.mono Finset.inter_subset_left Finset.subset_union_right
  have hinitial : (∑ k ∈ P ∩ S n, ‖modeValue (S n) (a n 0) k‖) ≤ ε / 2 := by
    refine le_trans ?_ (hQ₁ _ hd₁)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k hk
    have hkS := (Finset.mem_inter.mp hk).2
    rw [modeValue_of_mem _ hkS, hini n ⟨k, hkS⟩]
  have hrem : 48 * M ^ 2 * (t : ℝ) ^ (1 / 4 : ℝ) / (Real.sqrt (r ^ 2) * ν ^ (3 / 4 : ℝ)) ≤ ε / 2 := by
    have hpt : (t : ℝ) ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow t.property.1 t.property.2 (by norm_num)
    rw [Real.sqrt_sq hr.le]
    calc
      _ ≤ 48 * M ^ 2 * T ^ (1 / 4 : ℝ) / (r * ν ^ (3 / 4 : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpt (by positivity)) (by positivity)
      _ = D / r := by dsimp only [D]; rw [div_div, mul_comm r]
      _ ≤ ε / 2 := by
        have he : ε / 2 * r = D + 1 := by dsimp only [r]; field_simp
        rw [div_le_iff₀ hr, he]
        linarith
  refine (galerkin_tail_mass_le hν t.property.1 hM (sq_pos_of_pos hr) Finset.inter_subset_right
    (fun k hk => hQ₂ k (Finset.disjoint_left.mp hd₂ hk))
    (fun s hs => ha n s ⟨hs.1, hs.2.trans t.property.2⟩)
    (fun s hs => hbound n s ⟨hs.1, hs.2.trans t.property.2⟩)).trans ?_
  linarith

end NavierStokes
