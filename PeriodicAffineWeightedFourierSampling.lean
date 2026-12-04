import PeriodicAffineFourierSampling
import FourierLattice

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The inverse-square weighted samples retain an additional two powers
    of the root scale. Low lattice modes use the test's L¹ norm; high modes
    use its L² norm. -/
theorem sum_inv_frequency_sq_affineScalarFourierTest_le
    {scale : ℝ} (hscale : 1 ≤ scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Finset WaveVector) :
    (∑ k ∈ K, ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ^ 2 *
      (frequencyMagnitude k ^ 2)⁻¹) ≤
      2 * scale * (∫ y, ‖F y‖) ^ 2 + scale * ∫ y, ‖F y‖ ^ 2 := by
  classical
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let L₁ := ∫ y, ‖F y‖
  let L₂ := ∫ y, ‖F y‖ ^ 2
  let c (k : WaveVector) := ‖affineScalarFourierTest B center F k‖ ^ 2
  let w (k : WaveVector) := (frequencyMagnitude k ^ 2)⁻¹
  let lo := K.filter fun k => frequencyMagnitude k ≤ scale
  let hi := K.filter fun k => ¬ frequencyMagnitude k ≤ scale
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hw (k : WaveVector) : 0 ≤ w k := inv_nonneg.mpr (sq_nonneg _)
  have hc (k : WaveVector) : 0 ≤ c k := sq_nonneg _
  have hcoeff (k : WaveVector) : ‖affineScalarFourierTest B center F k‖ ≤ L₁ := by
    change ‖∫ y, F y * modeCharacter k (B y + center)‖ ≤ ∫ y, ‖F y‖
    calc
      _ ≤ ∫ y, ‖F y * modeCharacter k (B y + center)‖ := norm_integral_le_integral_norm _
      _ = _ := by simp only [norm_mul, norm_modeCharacter, mul_one]
  have hlowMass : (∑ k ∈ lo, w k) ≤ 2 * scale :=
    sum_inv_frequency_sq_le_of_radius lo hscale (fun k hk => (Finset.mem_filter.mp hk).2)
  have hlow : (∑ k ∈ lo, c k * w k) ≤ 2 * scale * L₁ ^ 2 := by
    calc
      _ ≤ ∑ k ∈ lo, L₁ ^ 2 * w k := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcoeff k) 2) (hw k)
      _ = L₁ ^ 2 * ∑ k ∈ lo, w k := (Finset.mul_sum _ _ _).symm
      _ ≤ L₁ ^ 2 * (2 * scale) := mul_le_mul_of_nonneg_left hlowMass (sq_nonneg _)
      _ = _ := by ring
  have hsample : (∑ k ∈ hi, c k) ≤ scale ^ 3 * L₂ :=
    sum_sq_affineScalarFourierTest_le ha e hdet center corner hF hsupport hi
  have hhigh : (∑ k ∈ hi, c k * w k) ≤ scale * L₂ := by
    calc
      _ ≤ ∑ k ∈ hi, c k * (scale ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro k hk
        have hω : scale ≤ frequencyMagnitude k := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hk).2)
        have hweight : w k ≤ (scale ^ 2)⁻¹ :=
          (inv_le_inv₀ (sq_pos_of_pos (ha.trans_le hω)) (sq_pos_of_pos ha)).2
            (pow_le_pow_left₀ ha.le hω 2)
        exact mul_le_mul_of_nonneg_left hweight (hc k)
      _ = (scale ^ 2)⁻¹ * ∑ k ∈ hi, c k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ (scale ^ 2)⁻¹ * (scale ^ 3 * L₂) :=
        mul_le_mul_of_nonneg_left hsample (by positivity)
      _ = _ := by field_simp [ha.ne']
  calc
    _ = (∑ k ∈ lo, c k * w k) + ∑ k ∈ hi, c k * w k :=
      (Finset.sum_filter_add_sum_filter_not K (fun k => frequencyMagnitude k ≤ scale) (fun k => c k * w k)).symm
    _ ≤ _ := add_le_add hlow hhigh

end NavierStokes
