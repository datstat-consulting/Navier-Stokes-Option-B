import PeriodicAffineFilteredShellPressure
import PeriodicAnnularPressureGradientBound

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 2500000 in
/-- One-cell Fourier sampling bounds the real shell pairing with the full
    pressure on the original output annulus by the physical gradient energy. -/
theorem abs_periodicAffine_annularPressure_pairing_le_cellGradient
    {scale lo B : ℝ} (hscale : 1 ≤ scale) (hLo : 0 < lo) (hB : 1 ≤ B)
    (O : Finset WaveVector) (hO : ∀ k ∈ O, lo * scale ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ B * scale)
    (F : Space ≃L[ℝ] Space) (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (center corner cell : Space) {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hCell : tsupport f ⊆ affinePosition scale center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) :
    |∫ y : Space, scale⁻¹ ^ 2 *
      periodicTerminalAnnularPressure O (velocityFourierCoeff w) (affinePosition scale center F y) * f y| ≤
      ((9 * Real.sqrt ((5 * B) ^ 3) / lo ^ 2) * Real.sqrt (∫ y, |f y| ^ 2) / scale) *
        cellIntegral cell (gradientSquared w) := by
  have hs : 0 < scale := zero_lt_one.trans_le hscale
  let E := cellIntegral cell (gradientSquared w)
  let V := 9 / (lo * scale) ^ 2 * E
  let P := periodicStressPressureMode (periodicVelocityStressCoeff w)
  let A : Space →L[ℝ] Space := scale⁻¹ • F.toContinuousLinearMap
  let fC (y : Space) : ℂ := f y
  let G := affineScalarFourierTest A center fC
  have hE : 0 ≤ E := integral_nonneg (gradientSquared_nonneg w)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hP (k : WaveVector) (hk : k ∈ O) : ‖P k‖ ≤ V := by
    dsimp only [P]
    rw [← fourierPressure_velocityFourierCoeff_eq_stress hw]
    exact norm_fourierPressure_velocityFourierCoeff_le_cellGradient hw cell (mul_pos hLo hs) (hO k hk).1
  have hCount : (O.card : ℝ) ≤ (5 * (B * scale)) ^ 3 := by
    have hSub : O ⊆ annularCutoffModes (B * scale) := by
      intro k hk
      refine mem_annularCutoffModes.mpr ⟨?_, (hO k hk).2⟩
      intro h
      have hz := (hO k hk).1
      rw [h] at hz
      exact (not_le_of_gt (mul_pos hLo hs)) (by simpa [frequencyMagnitude, waveLengthSq] using hz)
    exact (show (O.card : ℝ) ≤ (annularCutoffModes (B * scale)).card by exact_mod_cast Finset.card_le_card hSub).trans
      (annularCutoffModes_card_le (one_le_mul_of_one_le_of_one_le hB hscale))
  have hPress : Real.sqrt (∑ k ∈ O, ‖P k‖ ^ 2) ≤ Real.sqrt ((5 * (B * scale)) ^ 3) * V := by
    calc
      _ ≤ Real.sqrt (∑ _k ∈ O, V ^ 2) := Real.sqrt_le_sqrt
        (Finset.sum_le_sum (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hP k hk) 2))
      _ ≤ Real.sqrt ((5 * (B * scale)) ^ 3 * V ^ 2) := by
        apply Real.sqrt_le_sqrt
        simpa only [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hCount (sq_nonneg V)
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hV]
  have hfC : Continuous fC := Complex.continuous_ofReal.comp hf
  have hSupp : tsupport fC ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    exact subset_tsupport f (fun hz => hy (by simp [fC, hz]))
  have hTest : (∑ k ∈ O, ‖G k‖ ^ 2) ≤ scale ^ 3 * ∫ y, ‖fC y‖ ^ 2 :=
    sum_sq_affineScalarFourierTest_le hs F hdet center corner hfC (hSupp.trans hCell) O
  have hPair : ‖∑ k ∈ O, P k * G k‖ ≤
      Real.sqrt (∑ k ∈ O, ‖P k‖ ^ 2) * Real.sqrt (∑ k ∈ O, ‖G k‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt O (fun k => ‖P k‖) (fun k => ‖G k‖)
  have hExact := integral_mul_periodicTerminalAnnularPressure_eq_stressModes hw O A center (scale⁻¹ ^ 2) hf hfc
  change |∫ y : Space, scale⁻¹ ^ 2 * periodicTerminalAnnularPressure O (velocityFourierCoeff w)
    (A y + center) * f y| ≤ _
  rw [hExact]
  change |(∑ k ∈ O, (↑(scale⁻¹ ^ 2) : ℂ) * P k * G k).re| ≤ _
  have hFactor : (∑ k ∈ O, (↑(scale⁻¹ ^ 2) : ℂ) * P k * G k) =
      (↑(scale⁻¹ ^ 2) : ℂ) * ∑ k ∈ O, P k * G k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hFactor]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ scale⁻¹ ^ 2 * ((Real.sqrt ((5 * (B * scale)) ^ 3) * V) *
        Real.sqrt (scale ^ 3 * ∫ y, ‖fC y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hPair.trans (mul_le_mul hPress (Real.sqrt_le_sqrt hTest)
        (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hV))) (sq_nonneg _)
    _ = _ := by
      have hA : Real.sqrt (scale ^ 3) = scale * Real.sqrt scale := by
        rw [show scale ^ 3 = scale ^ 2 * scale by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
      rw [show (5 * (B * scale)) ^ 3 = (5 * B) ^ 3 * scale ^ 3 by ring,
        Real.sqrt_mul (by positivity : 0 ≤ (5 * B) ^ 3), Real.sqrt_mul (pow_nonneg hs.le _), hA]
      simp only [fC, Complex.norm_real, Real.norm_eq_abs, V, E]
      have hSq := Real.sq_sqrt hs.le
      field_simp [hs.ne', hLo.ne']
      ring_nf
      rw [hSq]
      ring

#print axioms abs_periodicAffine_annularPressure_pairing_le_cellGradient

end NavierStokes
