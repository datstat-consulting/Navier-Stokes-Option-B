import FourierZeroOutputConvolution
import PeriodicFiniteSourceTest

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- The zero-output part of a finite bilinear source test is controlled
    uniformly in its input list. -/
theorem norm_sq_finitePeriodicSourceTest_le_zero_output
    {scale A : ℝ} (hscale : 0 < scale) (hA : 0 ≤ A)
    (J : Finset PeriodicSourceIndex) (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0)
    (H : PeriodicSourceIndex → ℂ)
    (hzero : ∀ z ∈ J, z.1.1 + z.2.1 = 0) (hH : ∀ z ∈ J, ‖H z‖ ≤ A) :
    ‖finitePeriodicSourceTest scale J H‖ ^ 2 ≤
      9 * A ^ 2 * scale ^ 2 * ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)) := by
  classical
  let D := J.image (fun z => z.1.1)
  let e : ((WaveVector × Fin 3) × Fin 3) ↪ PeriodicSourceIndex :=
    ⟨fun z => ((z.1.1, z.1.2), (-z.1.1, z.2)), by
      rintro ⟨⟨n, i⟩, j⟩ ⟨⟨m, p⟩, q⟩ h
      have hn : n = m := congrArg (fun z : PeriodicSourceIndex => z.1.1) h
      have hi : i = p := congrArg (fun z : PeriodicSourceIndex => z.1.2) h
      have hj : j = q := congrArg (fun z : PeriodicSourceIndex => z.2.2) h
      subst n; subst i; subst j; rfl⟩
  let K := (D.product (Finset.univ : Finset (Fin 3))).product (Finset.univ : Finset (Fin 3))
  let w (n : WaveVector) := (frequencyMagnitude n ^ 2)⁻¹ * (frequencyMagnitude n ^ 2)⁻¹
  let f (z : PeriodicSourceIndex) := (frequencyMagnitude z.1.1 ^ 2)⁻¹ * (frequencyMagnitude z.2.1 ^ 2)⁻¹
  have hsub : J ⊆ K.map e := by
    intro z hz
    rcases z with ⟨⟨n, i⟩, ⟨k, j⟩⟩
    have hk : k = -n := by
      have h : n + k = 0 := hzero ((n, i), (k, j)) hz
      exact add_left_cancel (h.trans (add_neg_cancel n).symm)
    subst k
    apply Finset.mem_map.mpr
    refine ⟨((n, i), j), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩,
      Finset.mem_univ _⟩
  have hf (z : PeriodicSourceIndex) : 0 ≤ f z := by dsimp only [f]; positivity
  have hterm : (∑ z ∈ J, ‖H z‖ ^ 2 /
      (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)) ≤ A ^ 2 * ∑ z ∈ J, f z := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    have hs := pow_le_pow_left₀ (norm_nonneg (H z)) (hH z hz) 2
    change ‖H z‖ ^ 2 / _ ≤ A ^ 2 * ((frequencyMagnitude z.1.1 ^ 2)⁻¹ *
      (frequencyMagnitude z.2.1 ^ 2)⁻¹)
    rw [div_eq_mul_inv, mul_inv_rev, mul_comm (frequencyMagnitude z.2.1 ^ 2)⁻¹]
    exact mul_le_mul_of_nonneg_right hs (hf z)
  have hfactor : (∑ z ∈ K.map e, f z) = 9 * ∑ n ∈ D, w n := by
    rw [Finset.sum_map]
    change (∑ z ∈ (D.product (Finset.univ : Finset (Fin 3))).product
      (Finset.univ : Finset (Fin 3)), (frequencyMagnitude z.1.1 ^ 2)⁻¹ *
        (frequencyMagnitude (-z.1.1) ^ 2)⁻¹) = _
    simp only [frequencyMagnitude_neg]
    change (∑ z ∈ (D.product (Finset.univ : Finset (Fin 3))).product
      (Finset.univ : Finset (Fin 3)), w z.1.1) = _
    calc
      _ = ∑ z ∈ D.product (Finset.univ : Finset (Fin 3)), ∑ _j : Fin 3, w z.1 :=
        Finset.sum_product _ _ _
      _ = 3 * ∑ z ∈ D.product (Finset.univ : Finset (Fin 3)), w z.1 := by
        simp [Finset.mul_sum, nsmul_eq_mul]
      _ = 3 * (∑ n ∈ D, ∑ _i : Fin 3, w n) :=
        congrArg (fun x : ℝ => 3 * x)
          (Finset.sum_product D (Finset.univ : Finset (Fin 3)) (fun z => w z.1))
      _ = _ := by simp [Finset.mul_sum, nsmul_eq_mul]; ring
  rw [norm_sq_finitePeriodicSourceTest hscale J hJ H]
  calc
    _ ≤ scale ^ 2 * (A ^ 2 * ∑ z ∈ J, f z) := mul_le_mul_of_nonneg_left hterm (sq_nonneg _)
    _ ≤ scale ^ 2 * (A ^ 2 * ∑ z ∈ K.map e, f z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hf z)) (sq_nonneg _)) (sq_nonneg _)
    _ = scale ^ 2 * (A ^ 2 * (9 * ∑ n ∈ D, w n)) := by rw [hfactor]
    _ ≤ scale ^ 2 * (A ^ 2 * (9 * ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_inv_frequency_fourth_le D) (by norm_num)) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

end NavierStokes
