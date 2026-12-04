import PeriodicAffineFourierSampling
import FourierLattice

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- Inverse-frequency weighted samples have the quadratic scale growth
    supplied by the L¹ and L² norms of a chart test. -/
theorem sum_inv_frequency_affineScalarFourierTest_le
    {scale : ℝ} (hscale : 1 ≤ scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Finset WaveVector) (hK : (0 : WaveVector) ∉ K) :
    (∑ k ∈ K, ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ^ 2 /
      frequencyMagnitude k) ≤
      2 * scale ^ 2 * (∫ y, ‖F y‖) ^ 2 + scale ^ 2 * ∫ y, ‖F y‖ ^ 2 := by
  classical
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let L₁ := ∫ y, ‖F y‖
  let L₂ := ∫ y, ‖F y‖ ^ 2
  let c (k : WaveVector) := ‖affineScalarFourierTest B center F k‖ ^ 2
  let lo := K.filter fun k => frequencyMagnitude k ≤ scale
  let hi := K.filter fun k => ¬ frequencyMagnitude k ≤ scale
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hc (k : WaveVector) : 0 ≤ c k := sq_nonneg _
  have hω (k : WaveVector) (hk : k ∈ K) : 0 < frequencyMagnitude k := by
    have hk0 : k ≠ 0 := fun h => hK (h ▸ hk)
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos hk0))
  have hcoeff (k : WaveVector) : ‖affineScalarFourierTest B center F k‖ ≤ L₁ := by
    change ‖∫ y, F y * modeCharacter k (B y + center)‖ ≤ ∫ y, ‖F y‖
    calc
      _ ≤ ∫ y, ‖F y * modeCharacter k (B y + center)‖ := norm_integral_le_integral_norm _
      _ = _ := by simp only [norm_mul, norm_modeCharacter, mul_one]
  have hmass : (∑ k ∈ lo, (frequencyMagnitude k ^ 2)⁻¹) ≤ 2 * scale :=
    sum_inv_frequency_sq_le_of_radius lo hscale (fun k hk => (Finset.mem_filter.mp hk).2)
  have hlow : (∑ k ∈ lo, c k / frequencyMagnitude k) ≤ 2 * scale ^ 2 * L₁ ^ 2 := by
    calc
      _ ≤ ∑ k ∈ lo, L₁ ^ 2 * (scale * (frequencyMagnitude k ^ 2)⁻¹) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkK := (Finset.mem_filter.mp hk).1
        have hklo := (Finset.mem_filter.mp hk).2
        have hweight : (frequencyMagnitude k)⁻¹ ≤ scale * (frequencyMagnitude k ^ 2)⁻¹ := by
          calc
            _ = frequencyMagnitude k * (frequencyMagnitude k ^ 2)⁻¹ := by
              field_simp [(hω k hkK).ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right hklo (by positivity)
        rw [div_eq_mul_inv]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hcoeff k) 2) hweight
          (inv_nonneg.mpr (hω k hkK).le) (sq_nonneg _)
      _ = L₁ ^ 2 * scale * ∑ k ∈ lo, (frequencyMagnitude k ^ 2)⁻¹ := by
        simp only [Finset.mul_sum, mul_assoc]
      _ ≤ L₁ ^ 2 * scale * (2 * scale) :=
        mul_le_mul_of_nonneg_left hmass (mul_nonneg (sq_nonneg _) ha.le)
      _ = _ := by ring
  have hsample : (∑ k ∈ hi, c k) ≤ scale ^ 3 * L₂ :=
    sum_sq_affineScalarFourierTest_le ha e hdet center corner hF hsupport hi
  have hhigh : (∑ k ∈ hi, c k / frequencyMagnitude k) ≤ scale ^ 2 * L₂ := by
    calc
      _ ≤ ∑ k ∈ hi, c k * scale⁻¹ := by
        apply Finset.sum_le_sum
        intro k hk
        have hkK := (Finset.mem_filter.mp hk).1
        have hlarge : scale ≤ frequencyMagnitude k := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hk).2)
        have hweight : (frequencyMagnitude k)⁻¹ ≤ scale⁻¹ :=
          (inv_le_inv₀ (hω k hkK) ha).2 hlarge
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hweight (hc k)
      _ = scale⁻¹ * ∑ k ∈ hi, c k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ scale⁻¹ * (scale ^ 3 * L₂) := mul_le_mul_of_nonneg_left hsample (inv_nonneg.mpr ha.le)
      _ = _ := by field_simp [ha.ne']
  calc
    _ = (∑ k ∈ lo, c k / frequencyMagnitude k) + ∑ k ∈ hi, c k / frequencyMagnitude k :=
      (Finset.sum_filter_add_sum_filter_not K (fun k => frequencyMagnitude k ≤ scale)
        (fun k => c k / frequencyMagnitude k)).symm
    _ ≤ _ := add_le_add hlow hhigh

end NavierStokes
