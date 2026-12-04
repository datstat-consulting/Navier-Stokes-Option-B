import PeriodicAffineBilinearTransposition
import PeriodicFiniteSourceTest
import PeriodicLowFrequencyAffine

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- A second-input Fourier profile replaces the product of the two bare
    inverse-frequency masses. The estimate is uniform in the finite
    second-input list once the weighted profile sum is controlled. -/
theorem norm_sq_finiteAffineSource_le_second_profile
    {M A B : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (H : PeriodicSourceIndex → ℂ) (Z : WaveVector → ℝ)
    (hZ : ∀ k ∈ S, 0 ≤ Z k)
    (hH : ∀ z ∈ affineResidualInputPairs M S,
      ‖H z‖ ≤ (A + B * frequencyMagnitude z.1.1) * Z z.2.1) :
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S) H‖ ^ 2 ≤
      18 * (A ^ 2 * (2 * M) + B ^ 2 * (5 * M) ^ 3) *
        ∑ k ∈ S, Z k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ := by
  classical
  let D := annularCutoffModes M
  let J := affineResidualInputPairs M S
  let f (n : WaveVector) := 2 * A ^ 2 * (frequencyMagnitude n ^ 2)⁻¹ + 2 * B ^ 2
  let g (k : WaveVector) := Z k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹
  have hD (n : WaveVector) (hn : n ∈ D) : n ≠ 0 ∧ frequencyMagnitude n ≤ M :=
    mem_annularCutoffModes.mp hn
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hn, _⟩ := Finset.mem_product.mp hz₁
    obtain ⟨hk, _⟩ := Finset.mem_product.mp hz₂
    exact ⟨(hD _ hn).1, fun h => hS (h ▸ hk)⟩
  have hf (n : WaveVector) : 0 ≤ f n := by dsimp only [f]; positivity
  have hg (k : WaveVector) : 0 ≤ g k := by dsimp only [g]; positivity
  have hpoint (z : PeriodicSourceIndex) (hz : z ∈ J) :
      ‖H z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2) ≤
        f z.1.1 * g z.2.1 := by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hn, _⟩ := Finset.mem_product.mp hz₁
    obtain ⟨hk, _⟩ := Finset.mem_product.mp hz₂
    have hω : 0 < frequencyMagnitude z.1.1 :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos (hD _ hn).1))
    have hcoef : 0 ≤ (A + B * frequencyMagnitude z.1.1) * Z z.2.1 :=
      mul_nonneg (add_nonneg hA (mul_nonneg hB hω.le)) (hZ _ hk)
    have hsquare := pow_le_pow_left₀ (norm_nonneg (H z)) (hH z hz) 2
    have hsplit : (A + B * frequencyMagnitude z.1.1) ^ 2 *
        (frequencyMagnitude z.1.1 ^ 2)⁻¹ ≤ f z.1.1 := by
      dsimp only [f]
      field_simp [hω.ne']
      nlinarith [sq_nonneg (A - B * frequencyMagnitude z.1.1)]
    calc
      _ ≤ ((A + B * frequencyMagnitude z.1.1) * Z z.2.1) ^ 2 /
          (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2) :=
        div_le_div_of_nonneg_right hsquare (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ((A + B * frequencyMagnitude z.1.1) ^ 2 * (frequencyMagnitude z.1.1 ^ 2)⁻¹) * g z.2.1 := by
        dsimp only [g]
        rw [div_eq_mul_inv, mul_inv_rev, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsplit (hg _)
  have hfactor : (∑ z ∈ J, f z.1.1 * g z.2.1) =
      9 * (∑ n ∈ D, f n) * (∑ k ∈ S, g k) := by
    change (∑ z ∈ (D.product (Finset.univ : Finset (Fin 3))).product
      (S.product (Finset.univ : Finset (Fin 3))), f z.1.1 * g z.2.1) = _
    calc
      _ = ∑ x ∈ D.product (Finset.univ : Finset (Fin 3)),
            ∑ y ∈ S.product (Finset.univ : Finset (Fin 3)), f x.1 * g y.1 :=
        Finset.sum_product (D.product (Finset.univ : Finset (Fin 3)))
          (S.product (Finset.univ : Finset (Fin 3))) (fun z : PeriodicSourceIndex => f z.1.1 * g z.2.1)
      _ = _ := by
        have hx : (∑ x ∈ D.product (Finset.univ : Finset (Fin 3)), f x.1) =
            3 * (∑ n ∈ D, f n) := by
          calc
            _ = ∑ n ∈ D, ∑ _j : Fin 3, f n :=
              Finset.sum_product D (Finset.univ : Finset (Fin 3)) (fun x => f x.1)
            _ = _ := by simp [Finset.mul_sum, nsmul_eq_mul]
        have hy : (∑ y ∈ S.product (Finset.univ : Finset (Fin 3)), g y.1) =
            3 * (∑ k ∈ S, g k) := by
          calc
            _ = ∑ k ∈ S, ∑ _i : Fin 3, g k :=
              Finset.sum_product S (Finset.univ : Finset (Fin 3)) (fun x => g x.1)
            _ = _ := by simp [Finset.mul_sum, nsmul_eq_mul]
        calc
          _ = (∑ x ∈ D.product (Finset.univ : Finset (Fin 3)), f x.1) *
                (∑ y ∈ S.product (Finset.univ : Finset (Fin 3)), g y.1) := by
            rw [Finset.sum_mul_sum]
          _ = _ := by rw [hx, hy]; ring
  have hlow : (∑ n ∈ D, f n) ≤ 2 * A ^ 2 * (2 * M) + 2 * B ^ 2 * (5 * M) ^ 3 := by
    have hfreq : (∑ n ∈ D, (frequencyMagnitude n ^ 2)⁻¹) ≤ 2 * M :=
      sum_inv_frequency_sq_le_of_radius D hM (fun n hn => (hD n hn).2)
    have hcard : (D.card : ℝ) ≤ (5 * M) ^ 3 := annularCutoffModes_card_le hM
    dsimp only [f]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    apply add_le_add (mul_le_mul_of_nonneg_left hfreq (by positivity))
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hcard (show 0 ≤ 2 * B ^ 2 by positivity))
  rw [norm_sq_finitePeriodicSourceTest zero_lt_one J hJ H]
  simp only [one_pow, one_mul]
  calc
    _ ≤ ∑ z ∈ J, f z.1.1 * g z.2.1 := Finset.sum_le_sum hpoint
    _ = 9 * (∑ n ∈ D, f n) * (∑ k ∈ S, g k) := hfactor
    _ ≤ 9 * (2 * A ^ 2 * (2 * M) + 2 * B ^ 2 * (5 * M) ^ 3) * (∑ k ∈ S, g k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (by norm_num))
        (Finset.sum_nonneg fun _ _ => hg _)
    _ = _ := by dsimp only [g]; ring

end NavierStokes
