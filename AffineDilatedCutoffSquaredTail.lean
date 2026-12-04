import AnnularCutoffTail

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1900000 in
/-- A shifted dilated cutoff has a squared Fourier tail controlled by a
    moment of the original profile whenever the selected region is separated
    from its unchanged modulation center. -/
theorem integral_sq_norm_shiftedFourier_dilatedSpatialCutoff_le
    (χ : 𝓢(V, ℂ)) {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (m : ℕ)
    (η : V) {S : Set V} (hS : MeasurableSet S) (hGap : ∀ ξ ∈ S, d ≤ ‖ξ - η‖) :
    (∫ ξ in S, ‖(𝓕 (dilatedSpatialCutoff χ R hR.ne') : 𝓢(V, ℂ)) (ξ - η)‖ ^ 2) ≤
      (R ^ 3 / (R * d) ^ (2 * m)) * ∫ z : V, ‖z‖ ^ (2 * m) * ‖(𝓕 χ : 𝓢(V, ℂ)) z‖ ^ 2 := by
  let ψ := (𝓕 χ : 𝓢(V, ℂ))
  let φ := (𝓕 (dilatedSpatialCutoff χ R hR.ne') : 𝓢(V, ℂ))
  let M (z : V) := ‖z‖ ^ (2 * m) * ‖ψ z‖ ^ 2
  let h (ξ : V) := ‖φ (ξ - η)‖ ^ 2
  let C := R ^ 6 / (R * d) ^ (2 * m)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hM₀ (z : V) : 0 ≤ M z := by dsimp only [M]; positivity
  have hM : Integrable M := by
    let D := SchwartzMap.seminorm ℂ 0 0 ψ
    refine ((ψ.integrable_pow_mul volume (2 * m)).const_mul D).mono'
      ((continuous_norm.pow (2 * m)).mul (ψ.continuous.norm.pow 2)).aestronglyMeasurable ?_
    filter_upwards [] with z
    rw [Real.norm_of_nonneg (hM₀ z)]
    calc
      _ = (‖z‖ ^ (2 * m) * ‖ψ z‖) * ‖ψ z‖ := by dsimp only [M]; ring
      _ ≤ (‖z‖ ^ (2 * m) * ‖ψ z‖) * D :=
        mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ ψ z) (by positivity)
      _ = _ := mul_comm _ _
  have hhInt : Integrable h := by
    let N := SchwartzMap.seminorm ℂ 0 0 φ
    have hφ : Integrable (fun z : V => ‖φ z‖ ^ 2) := by
      refine (φ.integrable.norm.const_mul N).mono' (φ.continuous.norm.pow 2).aestronglyMeasurable ?_
      filter_upwards [] with z
      rw [Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_comm N]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ φ z) (norm_nonneg _)
    exact hφ.comp_sub_right η
  have hPoint (ξ : V) (hξ : ξ ∈ S) : h ξ ≤ C * M (R • (ξ - η)) := by
    have hDist : R * d ≤ ‖R • (ξ - η)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_mul_of_nonneg_left (hGap ξ hξ) hR.le
    have hPow := pow_le_pow_left₀ (mul_nonneg hR.le hd.le) hDist (2 * m)
    have hDen : 0 < (R * d) ^ (2 * m) := pow_pos (mul_pos hR hd) _
    have hFac : 1 ≤ ‖R • (ξ - η)‖ ^ (2 * m) / (R * d) ^ (2 * m) := (le_div_iff₀ hDen).mpr
      (by rw [one_mul]; exact hPow)
    dsimp only [h, φ]
    rw [fourier_dilatedSpatialCutoff χ hR, show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace],
      norm_mul, Complex.norm_of_nonneg (pow_nonneg hR.le _), mul_pow, ← pow_mul]
    change R ^ 6 * ‖ψ (R • (ξ - η))‖ ^ 2 ≤ C * M (R • (ξ - η))
    calc
      _ ≤ R ^ 6 * (‖R • (ξ - η)‖ ^ (2 * m) / (R * d) ^ (2 * m) * ‖ψ (R • (ξ - η))‖ ^ 2) := by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hFac (sq_nonneg ‖ψ (R • (ξ - η))‖)) (pow_nonneg hR.le 6))
      _ = _ := by dsimp only [C, M]; ring
  have hInt : Integrable (fun ξ : V => C * M (R • (ξ - η))) :=
    ((hM.comp_smul hR.ne').comp_sub_right η).const_mul C
  calc
    _ ≤ ∫ ξ in S, C * M (R • (ξ - η)) := integral_mono_ae hhInt.integrableOn hInt.integrableOn
      ((ae_restrict_mem hS).mono hPoint)
    _ ≤ ∫ ξ : V, C * M (R • (ξ - η)) :=
      setIntegral_le_integral hInt (ae_of_all _ fun x => mul_nonneg hC (hM₀ _))
    _ = C * ∫ ξ : V, M (R • ξ) := by
      rw [integral_const_mul]
      congr 1
      simpa only [sub_eq_add_neg] using (integral_add_right_eq_self (fun ξ : V => M (R • ξ)) (-η))
    _ = _ := by
      rw [(volume : Measure V).integral_comp_smul_of_nonneg M R (hR := hR.le),
        show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace], smul_eq_mul]
      dsimp only [C, M, ψ]
      field_simp [hR.ne']
      <;> ring

#print axioms integral_sq_norm_shiftedFourier_dilatedSpatialCutoff_le

end NavierStokes
