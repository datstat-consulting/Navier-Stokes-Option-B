import PeriodicAffineWeightedFourierSampling
import GradientPlancherel

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
/-- The full-lattice affine pairing with one mean-zero velocity component
    is bounded by the physical gradient energy and the weighted test budget. -/
theorem norm_sq_tsum_affineShellVelocityComponent_le_gradient
    {scale : ℝ} (hscale : 1 ≤ scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner cell : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)})
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (hmean : velocityFourierCoeff w 0 = 0)
    (i : Fin 3) :
    let A := affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F
    ‖∑' k : WaveVector, velocityFourierCoeff w k i * A k‖ ^ 2 ≤
      scale * (2 * (∫ x, ‖F x‖) ^ 2 + ∫ x, ‖F x‖ ^ 2) * cellIntegral cell (gradientSquared w) := by
  classical
  intro A
  let c := velocityFourierCoeff w
  let E := cellIntegral cell (gradientSquared w)
  let Z := 2 * (∫ x, ‖F x‖) ^ 2 + ∫ x, ‖F x‖ ^ 2
  let f (k : WaveVector) := ‖gradientAmplitude w (k, i)‖
  let g (k : WaveVector) := ‖A k‖ / frequencyMagnitude k
  have hE : 0 ≤ E := integral_nonneg (gradientSquared_nonneg w)
  have hZ : 0 ≤ Z := add_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hcoeff : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hsample (k : WaveVector) : ‖A k‖ ≤ ∫ y, ‖F y‖ := by
    unfold A affineScalarFourierTest
    calc
      _ ≤ ∫ y, ‖F y * modeCharacter k ((scale⁻¹ • e.toContinuousLinearMap) y + center)‖ :=
        norm_integral_le_integral_norm _
      _ = _ := by simp only [norm_mul, norm_modeCharacter, mul_one]
  have hs : Summable (fun k => ‖c k i * A k‖) := by
    apply (hcoeff.mul_right (∫ y, ‖F y‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm (c k) i) (hsample k) (norm_nonneg _) (norm_nonneg _)
  have hprod (k : WaveVector) : ‖c k i * A k‖ = f k * g k := by
    by_cases hk : k = 0
    · subst k
      simp [c, hmean, f, gradientAmplitude, frequencyMagnitude, waveLengthSq]
    have hω : 0 < frequencyMagnitude k :=
      mul_pos (by positivity : 0 < 2 * Real.pi) (Real.sqrt_pos.mpr (waveLengthSq_pos hk))
    dsimp only [f, g, gradientAmplitude, c]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hω.le]
    field_simp [hω.ne']
  have hPlancherel := gradientAmplitude_hasSum_sq hw.1 hw.2.1 cell
  have hf (K : Finset WaveVector) : (∑ k ∈ K, f k ^ 2) ≤ E := by
    let emb : WaveVector ↪ WaveVector × Fin 3 := ⟨fun k => (k, i), fun _ _ h => congrArg Prod.fst h⟩
    have h := hPlancherel.summable.sum_le_tsum (K.map emb) (fun z _ => sq_nonneg _)
    rw [Finset.sum_map, hPlancherel.tsum_eq] at h
    exact h
  have hg (K : Finset WaveVector) : (∑ k ∈ K, g k ^ 2) ≤ scale * Z := by
    calc
      _ = ∑ k ∈ K, ‖A k‖ ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [g]
        rw [div_pow, div_eq_mul_inv]
      _ ≤ _ := by
        simpa only [A, Z, mul_add, mul_assoc, mul_left_comm] using
          sum_inv_frequency_sq_affineScalarFourierTest_le hscale e hdet center corner hF hsupport K
  have hbound : (∑' k, ‖c k i * A k‖) ≤ Real.sqrt (scale * Z * E) := by
    apply hs.tsum_le_of_sum_le
    intro K
    rw [show (∑ k ∈ K, ‖c k i * A k‖) = ∑ k ∈ K, f k * g k from Finset.sum_congr rfl fun k _ => hprod k]
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ (∑ k ∈ K, f k ^ 2) * (∑ k ∈ K, g k ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq K f g
      _ ≤ E * (scale * Z) := mul_le_mul (hf K) (hg K) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hE
      _ = _ := mul_comm _ _
  have hnorm := (norm_tsum_le_tsum_norm hs).trans hbound
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
    (Real.sq_sqrt (mul_nonneg (mul_nonneg hscale₀.le hZ) hE))

end NavierStokes
