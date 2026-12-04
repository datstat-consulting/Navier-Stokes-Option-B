import PeriodicRecordedAffineAnnularStressCutoff
import PeriodicRecordedAffineAnnularConvection
import PeriodicRecordedAffineWeightedAnnularComparable

open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3400000 in
/-- Subtracting the weighted comparable convection in the original
    equation from the cutoff field's physical stress gives the output
    projection error and the two exact cutoff corrections. -/
theorem periodicTerminalWeightedAnnular_stress_sub_comparable
    (scale : ℝˣ) (F : Space ≃L[ℝ] Space) (center y : Space)
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    (O : Finset WaveVector) (g : WaveVector → ℝ)
    {χ : Space → ℝ} (hχ : DifferentiableAt ℝ χ y) :
    let v := periodicTerminalWeightedSectionRead O g (velocityFourierCoeff w)
    let B := parabolicFrame (fun _ : ℝ => scale) (fun _ => F) 0
    let X (x : Space) := B x + center
    let A := spatialTranspose B.toContinuousLinearMap
    let W (x : Space) := A (v (X x))
    let Wcut (x : Space) := χ x • W x
    let raised := affineSharp F ∘ W
    let raisedCut := affineSharp F ∘ Wcut
    let σ := (scale : ℝ)⁻¹ ^ 2
    let c := fullConvection (velocityFourierCoeff v) (velocityFourierCoeff v)
    let self (x : Space) := transportVelocity v v (X x)
    let weighted (x : Space) := periodicTerminalWeightedSectionRead O g c (X x)
    (fderiv ℝ Wcut y (raisedCut y) + spatialDivergence raisedCut y • Wcut y) -
        χ y • A (σ • weighted y) =
      χ y • A (σ • (self y - weighted y)) +
        (χ y ^ 2 - χ y) • A (σ • self y) +
        (2 * χ y * fderiv ℝ χ y (raised y)) • W y := by
  intro v B X A W Wcut raised raisedCut σ c self weighted
  have hv := smoothPeriodicSolenoidal_periodicTerminalWeightedSectionRead hw O g
  have hdiff := hv.1.differentiable (by simp)
  have hDiv (x : Space) : spatialDivergence v x = 0 := by
    have hpartial (i : Fin 3) : coordinateDerivative i (fun y => v y i) x =
        fderiv ℝ v x (basis i) i := by
      have h := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x
        (hdiff x).hasFDerivAt
      exact congrArg (fun f : Space →L[ℝ] ℝ => f (basis i)) h.fderiv
    unfold spatialDivergence
    simp_rw [hpartial]
    exact hv.2.2 x
  have hStress := parabolicAffineCutoff_stressDivergence_eq scale F center y hdiff hDiv hχ
  change fderiv ℝ Wcut y (raisedCut y) + spatialDivergence raisedCut y • Wcut y =
    χ y ^ 2 • A (σ • fderiv ℝ v (X y) (v (X y))) +
      (2 * χ y * fderiv ℝ χ y (raised y)) • W y at hStress
  rw [hStress, ← transportVelocity_eq_fderiv_terminal hv.1 v]
  change χ y ^ 2 • A (σ • self y) + _ - χ y • A (σ • weighted y) = _
  rw [smul_sub, map_sub, smul_sub, sub_smul]
  abel

#print axioms periodicTerminalWeightedAnnular_stress_sub_comparable

end NavierStokes
