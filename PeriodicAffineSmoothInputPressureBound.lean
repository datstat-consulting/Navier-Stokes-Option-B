import PeriodicAffineSmoothInputGate
import PeriodicAffineFiniteRetainedSource
import PeriodicAffineSelectedPressureBound

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3600000 in
/-- The pressure selected by the two smooth input gates spends the
    physical gradient energy of the unmodified velocity on that slice. -/
theorem SolvesOn.norm_affineSmoothInputPressurePairing_le_cellGradient
    {T ν t scale M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (hscale : 0 < scale) (hM : 0 < M)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner cell : Space) {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hCell : tsupport χ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {Ψ : Space → Space} (hΨ : Continuous Ψ) (E : Finset WaveVector)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) :
    let D := affineRetainedInputModes M (4 * R)
    let c := velocityFourierCoeff (fun x => u (x, t))
    let cGated (n : WaveVector) := (w n : ℂ) • c n
    ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff D cGated cGated q *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
          (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q)‖ ≤
      (9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt E.card * M⁻¹ ^ 2 *
        Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2)) *
          cellIntegral cell (gradientSquared (fun x => u (x, t))) := by
  classical
  intro D c cGated
  let a (n : WaveVector) := if n ∈ D then cGated n else 0
  have hOff (n : WaveVector) (hn : n ∉ D) : w n = 0 := by
    by_contra hz
    exact hn ((mem_affineRetainedInputModes hM.le).mpr (hSupport n hz))
  have hc : a = cGated := by
    funext n
    by_cases hn : n ∈ D
    · exact if_pos hn
    · simp [a, cGated, hn, hOff n hn]
  have hD (n : WaveVector) (hn : n ∈ D) : M ≤ frequencyMagnitude n :=
    ((mem_affineRetainedInputModes hM.le).mp hn).1.le
  have hBound := norm_affineSelectedPressurePairing_cutoffDerivative_le_gradientBudget
    hscale hM e hdet center corner hχ hCell hΨ E D D D cGated (fun _ h => h) (fun _ h => h) hD hD
  change ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff D a a q *
    affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q)‖ ≤ _ at hBound
  rw [hc] at hBound
  have hGradient : (∑ n ∈ D, (frequencyMagnitude n * ‖cGated n‖) ^ 2) ≤
      cellIntegral cell (gradientSquared (fun x => u (x, t))) := by
    refine le_trans ?_ (sum_sq_weighted_velocityFourierCoeff_le_cellGradient
      (hu.smoothPeriodicSolenoidal_slice ht) cell D)
    apply Finset.sum_le_sum
    intro n _
    have hEn : ‖cGated n‖ ≤ ‖c n‖ := by
      simp only [cGated, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw n).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw n).2
    exact pow_le_pow_left₀ (mul_nonneg (frequencyMagnitude_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hEn (frequencyMagnitude_nonneg _)) 2
  exact hBound.trans (mul_le_mul_of_nonneg_left hGradient (by positivity))

#print axioms SolvesOn.norm_affineSmoothInputPressurePairing_le_cellGradient

end NavierStokes
