import GalerkinDuhamel
import Mathlib.Data.Real.Sqrt

/-!
# Truncation-independent heat estimate

The single derivative in the conservative nonlinearity costs
`(νt)⁻¹/²` after applying the heat semigroup. The convolution estimate
is in the Fourier ℓ¹ norm and has no dependence on the number of modes.
-/

open Finset

namespace NavierStokes

theorem wave_coordinate_le (k : WaveVector) (i : Fin 3) :
    |(k i : ℝ)| ≤ Real.sqrt (waveLengthSq k) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)

theorem norm_complexWave_le (k : WaveVector) : ‖complexWave k‖ ≤ Real.sqrt (waveLengthSq k) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  change ‖(k i : ℂ)‖ ≤ _
  rw [← Complex.ofReal_intCast, Complex.norm_real]
  exact wave_coordinate_le k i

theorem norm_waveDot_le (k : WaveVector) (a : ComplexVelocity) :
    ‖waveDot k a‖ ≤ 3 * Real.sqrt (waveLengthSq k) * ‖a‖ := by
  calc
    ‖waveDot k a‖ ≤ ∑ i, ‖(k i : ℂ) * a i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, Real.sqrt (waveLengthSq k) * ‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real]
      exact mul_le_mul (wave_coordinate_le k i) (norm_le_pi_norm a i) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem norm_lerayMode_le (k : WaveVector) (a : ComplexVelocity) : ‖lerayMode k a‖ ≤ 4 * ‖a‖ := by
  by_cases hk : k = 0
  · rw [hk, lerayMode_of_solenoidal (waveDot_zero_mode a)]
    linarith [norm_nonneg a]
  have hq := waveLengthSq_pos hk
  calc
    ‖lerayMode k a‖ ≤ ‖a‖ + ‖(waveDot k a / (waveLengthSq k : ℂ)) • complexWave k‖ := norm_sub_le _ _
    _ ≤ ‖a‖ + (3 * Real.sqrt (waveLengthSq k) * ‖a‖ / waveLengthSq k) * Real.sqrt (waveLengthSq k) := by
      rw [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
      exact add_le_add le_rfl (mul_le_mul
        (div_le_div_of_nonneg_right (norm_waveDot_le k a) hq.le) (norm_complexWave_le k)
        (norm_nonneg _) (by positivity))
    _ = 4 * ‖a‖ := by
      have hsq := Real.sq_sqrt hq.le
      field_simp
      linear_combination 3 * ‖a‖ * hsq

theorem norm_frequencyUnit : ‖frequencyUnit‖ = 2 * Real.pi := by
  simp [frequencyUnit, abs_of_pos Real.pi_pos]

theorem norm_real_smul_complexVelocity (r : ℝ) (a : ComplexVelocity) : ‖r • a‖ = |r| * ‖a‖ := by
  have h : r • a = (r : ℂ) • a := by
    funext i
    exact Complex.real_smul
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_convectiveCoefficient_le (S : Finset WaveVector) (a b : ModeState S) (k : WaveVector) :
    ‖convectiveCoefficient S a b k‖ ≤ 3 * (2 * Real.pi * Real.sqrt (waveLengthSq k)) *
      ∑ l ∈ S, ‖modeValue S a l‖ * ‖modeValue S b (k - l)‖ := by
  rw [convectiveCoefficient, norm_smul, norm_frequencyUnit]
  have hs : ‖∑ l ∈ S, waveDot k (modeValue S a l) • modeValue S b (k - l)‖ ≤
      ∑ l ∈ S, (3 * Real.sqrt (waveLengthSq k)) * (‖modeValue S a l‖ * ‖modeValue S b (k - l)‖) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro l _
    rw [norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_waveDot_le k (modeValue S a l)) (norm_nonneg _)
  rw [← Finset.mul_sum] at hs
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

private theorem sqrt_mul_exp_neg_le_one {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt r * Real.exp (-r) ≤ 1 := by
  have h₁ : Real.sqrt r ≤ r + 1 := by
    nlinarith [Real.sq_sqrt hr, sq_nonneg (Real.sqrt r - 1 / 2)]
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (Real.add_one_le_exp r)) (Real.exp_pos (-r)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₂
  exact h₂

theorem heatFactor_mul_wave_le {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (k : WaveVector) :
    heatFactor ν t k * (2 * Real.pi * Real.sqrt (waveLengthSq k)) ≤ (Real.sqrt (ν * t))⁻¹ := by
  let p : ℝ := 2 * Real.pi
  let q := waveLengthSq k
  let r := ν * t * (p ^ 2 * q)
  have hr : 0 ≤ r := by dsimp [r]; exact mul_nonneg (mul_pos hν ht).le (mul_nonneg (sq_nonneg _) (waveLengthSq_nonneg k))
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := waveLengthSq_nonneg k
  have hsqrt : Real.sqrt r = Real.sqrt (ν * t) * (p * Real.sqrt q) := by
    dsimp [r]
    rw [Real.sqrt_mul (mul_pos hν ht).le, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp]
  have he : heatFactor ν t k = Real.exp (-r) := by
    unfold heatFactor viscousRate
    congr 1
    dsimp [r, p, q]
    ring
  rw [he, inv_eq_one_div, le_div_iff₀ (Real.sqrt_pos.2 (mul_pos hν ht))]
  have hsm := sqrt_mul_exp_neg_le_one hr
  rw [hsqrt] at hsm
  convert hsm using 1
  dsimp [p, q]
  ring

theorem heated_projectedConvection_le {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (S : Finset WaveVector) (a b : ModeState S) (k : WaveVector) :
    ‖heatFactor ν t k • projectedConvection S a b k‖ ≤ (12 / Real.sqrt (ν * t)) *
      ∑ l ∈ S, ‖modeValue S a l‖ * ‖modeValue S b (k - l)‖ := by
  let J := ∑ l ∈ S, ‖modeValue S a l‖ * ‖modeValue S b (k - l)‖
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hh : 0 ≤ heatFactor ν t k := (Real.exp_pos _).le
  rw [norm_real_smul_complexVelocity, abs_of_nonneg hh]
  calc
    _ ≤ heatFactor ν t k * (4 * ‖convectiveCoefficient S a b k‖) :=
      mul_le_mul_of_nonneg_left (norm_lerayMode_le k _) hh
    _ ≤ heatFactor ν t k * (4 * (3 * (2 * Real.pi * Real.sqrt (waveLengthSq k)) * J)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_convectiveCoefficient_le S a b k) (by norm_num)) hh
    _ = 12 * (heatFactor ν t k * (2 * Real.pi * Real.sqrt (waveLengthSq k))) * J := by ring
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (heatFactor_mul_wave_le hν ht k) (by norm_num : (0 : ℝ) ≤ 12)) hJ
      simpa only [div_eq_mul_inv, J] using hb

noncomputable def modeMass (S : Finset WaveVector) (a : ModeState S) : ℝ :=
  ∑ k ∈ S, ‖modeValue S a k‖

theorem convolution_modeMass_le (S : Finset WaveVector) (a b : ModeState S) :
    (∑ k ∈ S, ∑ l ∈ S, ‖modeValue S a l‖ * ‖modeValue S b (k - l)‖) ≤
      modeMass S a * modeMass S b := by
  classical
  have hshift (l : WaveVector) : (∑ k ∈ S, ‖modeValue S b (k - l)‖) ≤ modeMass S b := by
    let S' := S.image (fun k => k - l)
    have hsum : (∑ k ∈ S', ‖modeValue S b k‖) = ∑ k ∈ S, ‖modeValue S b (k - l)‖ :=
      Finset.sum_image (fun _ _ _ _ h => sub_left_injective h)
    have he : (∑ k ∈ S', ‖modeValue S b k‖) = ∑ k ∈ S' ∩ S, ‖modeValue S b k‖ := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro k hk hk'
      have hkn : k ∉ S := fun h => hk' (Finset.mem_inter.mpr ⟨hk, h⟩)
      simp [hkn]
    rw [← hsum, he]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => norm_nonneg _
  rw [Finset.sum_comm]
  calc
    _ = ∑ l ∈ S, ‖modeValue S a l‖ * (∑ k ∈ S, ‖modeValue S b (k - l)‖) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ l ∈ S, ‖modeValue S a l‖ * modeMass S b :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hshift l) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-- Desingularized size of the bilinear Galerkin term after a positive heat time. -/
theorem heated_projectedConvection_mass_le {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (S : Finset WaveVector) (a b : ModeState S) :
    (∑ k ∈ S, ‖heatFactor ν t k • projectedConvection S a b k‖) ≤
      (12 / Real.sqrt (ν * t)) * (modeMass S a * modeMass S b) := by
  calc
    _ ≤ ∑ k ∈ S, (12 / Real.sqrt (ν * t)) *
        ∑ l ∈ S, ‖modeValue S a l‖ * ‖modeValue S b (k - l)‖ :=
      Finset.sum_le_sum fun k _ => heated_projectedConvection_le hν ht S a b k
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (convolution_modeMass_le S a b) (by positivity)

end NavierStokes
