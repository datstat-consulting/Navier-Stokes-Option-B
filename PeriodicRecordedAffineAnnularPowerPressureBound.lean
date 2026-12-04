import PeriodicRecordedAffineAnnularPowerPressure
import PeriodicSelectedPressureOutputFloor

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- The unequal power-selected inputs pay the exact longitudinal correction
    through their solenoidal gradients. Only the output annulus needs a
    positive proportional frequency floor. -/
theorem norm_affineAnnularPowerPressure_le_cellGradient
    {scale lo B M R : ℝ} (hscale : 1 ≤ scale) (hLo : 0 < lo) (hB : 1 ≤ B)
    (O : Finset WaveVector) (hO₀ : (0 : WaveVector) ∉ O)
    (hO : ∀ n ∈ O, lo * scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ B * scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner cell : Space) {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hCell : tsupport χ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {Ψ w : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hDiv : ∀ y, spatialDivergence Ψ y = 0)
    (hw : SmoothPeriodicSolenoidal w) (hmean : velocityFourierCoeff w 0 = 0) :
    ‖affineAnnularPowerPressure scale M R O e center (fun y => χ y • Ψ y) (velocityFourierCoeff w)‖ ≤
      ((9 * Real.sqrt ((5 * B) ^ 3) / lo ^ 2) * Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2) / scale) *
        cellIntegral cell (gradientSquared w) := by
  have hs : 0 < scale := zero_lt_one.trans_le hscale
  let c := velocityFourierCoeff w
  let a := lowInputModes R (fun n => if M < frequencyMagnitude n then c n else 0)
  let b := lowInputModes R c
  let D := annularCutoffModes R
  let G := cellIntegral cell (gradientSquared w)
  let F (y : Space) : ℂ := fderiv ℝ χ y (Ψ y)
  have hG : 0 ≤ G := integral_nonneg (gradientSquared_nonneg w)
  have hSym (n : WaveVector) : waveDot n (c n) = 0 := velocityFourierCoeff_solenoidal hw n
  have haSol (n : WaveVector) : waveDot n (a n) = 0 := by
    by_cases hR : frequencyMagnitude n ≤ R <;> by_cases hM : M < frequencyMagnitude n <;>
      simp [a, lowInputModes, hR, hM, hSym]
  have hbSol (n : WaveVector) : waveDot n (b n) = 0 := by
    by_cases hR : frequencyMagnitude n ≤ R <;> simp [b, lowInputModes, hR, hSym]
  have hb (n : WaveVector) (hn : n ∉ D) : b n = 0 := by
    by_cases h₀ : n = 0
    · simp [b, lowInputModes, h₀, show c 0 = 0 from hmean]
    · have hR : ¬ frequencyMagnitude n ≤ R := fun h => hn (mem_annularCutoffModes.mpr ⟨h₀, h⟩)
      simp [b, lowInputModes, hR]
  have hEnergy := sum_sq_weighted_velocityFourierCoeff_le_cellGradient hw cell D
  have haEnergy : (∑ n ∈ D, (frequencyMagnitude n * ‖a n‖) ^ 2) ≤ G := by
    refine (Finset.sum_le_sum (fun n hn => ?_)).trans hEnergy
    have hR := (mem_annularCutoffModes.mp hn).2
    by_cases hM : M < frequencyMagnitude n
    · simp [a, lowInputModes, hR, hM, c]
    · simp [a, lowInputModes, hR, hM, sq_nonneg]
  have hbEnergy : (∑ n ∈ D, (frequencyMagnitude n * ‖b n‖) ^ 2) ≤ G := by
    refine (Finset.sum_le_sum (fun n hn => ?_)).trans hEnergy
    have hR := (mem_annularCutoffModes.mp hn).2
    simp [b, lowInputModes, hR, c]
  let V := 9 / (lo * scale) ^ 2 * G
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hP (n : WaveVector) (hn : n ∈ O) : ‖periodicSelectedPressureCoeff D a b n‖ ≤ V := by
    refine (norm_periodicSelectedPressureCoeff_le_of_output_floor D a b hb haSol hbSol (mul_pos hLo hs)
      (hO n hn).1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul (Real.sqrt_le_sqrt haEnergy) (Real.sqrt_le_sqrt hbEnergy)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by rw [← sq, Real.sq_sqrt hG])
  have hCount : (O.card : ℝ) ≤ (5 * (B * scale)) ^ 3 := by
    have hSub : O ⊆ annularCutoffModes (B * scale) := fun n hn => mem_annularCutoffModes.mpr
      ⟨fun h => hO₀ (h ▸ hn), (hO n hn).2⟩
    exact (show (O.card : ℝ) ≤ (annularCutoffModes (B * scale)).card by exact_mod_cast Finset.card_le_card hSub).trans
      (annularCutoffModes_card_le (one_le_mul_of_one_le_of_one_le hB hscale))
  have hPressSq : Real.sqrt (∑ n ∈ O, ‖periodicSelectedPressureCoeff D a b n‖ ^ 2) ≤
      Real.sqrt ((5 * (B * scale)) ^ 3) * V := by
    calc
      _ ≤ Real.sqrt (∑ _n ∈ O, V ^ 2) := Real.sqrt_le_sqrt
        (Finset.sum_le_sum (fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hP n hn) 2))
      _ ≤ Real.sqrt ((5 * (B * scale)) ^ 3 * V ^ 2) := by
        apply Real.sqrt_le_sqrt
        simpa only [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hCount (sq_nonneg V)
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hV]
  have hF : Continuous F := Complex.continuous_ofReal.comp ((hχ.continuous_fderiv one_ne_zero).clm_apply hΨ.continuous)
  have hFs : tsupport F ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro y hy
    by_contra hn
    exact hy (by simp [F, fderiv_of_notMem_tsupport ℝ hn])
  have hdiv (y : Space) : spatialDivergence (fun y => χ y • Ψ y) y = fderiv ℝ χ y (Ψ y) :=
    spatialDivergence_cutoff_of_solenoidal (hχ.differentiable one_ne_zero y)
      (hΨ.differentiable one_ne_zero y) (hDiv y)
  unfold affineAnnularPowerPressure
  simp only [hdiv]
  change ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ n ∈ O, periodicSelectedPressureCoeff D a b n *
      affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F n)‖ ≤ _
  have hWork := norm_affineSelectedPressurePairing_le hs e hdet center corner hF (hFs.trans hCell) O D a b
  refine hWork.trans ?_
  calc
    _ ≤ (scale⁻¹ * Real.sqrt scale) * (Real.sqrt ((5 * (B * scale)) ^ 3) * V) *
        Real.sqrt (∫ y, ‖F y‖ ^ 2) := by gcongr
    _ = _ := by
      rw [show (5 * (B * scale)) ^ 3 = (5 * B) ^ 3 * (scale ^ 2 * scale) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
      simp only [F, Complex.norm_real, Real.norm_eq_abs, V]
      have h := Real.sq_sqrt hs.le
      field_simp [hs.ne', hLo.ne']
      ring_nf
      rw [h]
      ring

#print axioms norm_affineAnnularPowerPressure_le_cellGradient

end NavierStokes
