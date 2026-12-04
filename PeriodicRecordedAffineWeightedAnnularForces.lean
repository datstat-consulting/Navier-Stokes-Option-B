import PeriodicRecordedAffineWeightedAnnularMomentum
import PeriodicRecordedAffineAnnularDiffusion

open scoped ContDiff

namespace NavierStokes

/-- The pressure coefficients come from the full periodic velocity. Only
    their output is restricted by the weights of the velocity section. -/
noncomputable def periodicTerminalWeightedAnnularPressure
    (O : Finset WaveVector) (g : WaveVector → ℝ) (c : WaveVector → ComplexVelocity) (x : Space) : ℝ :=
  (scalarPolynomial O (fun k => (g k : ℂ) * fourierPressure c k) x).re

theorem spatialGradient_periodicTerminalWeightedAnnularPressure
    (O : Finset WaveVector) (g : WaveVector → ℝ) (c : WaveVector → ComplexVelocity) (x : Space) :
    spatialGradient (periodicTerminalWeightedAnnularPressure O g c) x =
      periodicTerminalWeightedSectionRead O g
        (fun k => fullProjectedConvection c c k - fullConvection c c k) x := by
  funext i
  let f := scalarPolynomial O (fun k => (g k : ℂ) * fourierPressure c k)
  have hf : HasFDerivAt f (fderiv ℝ f x) x :=
    ((smooth_scalarPolynomial _ _).differentiable (by simp) x).hasFDerivAt
  have h := Complex.reCLM.hasFDerivAt.comp x hf
  change HasFDerivAt (periodicTerminalWeightedAnnularPressure O g c)
    (Complex.reCLM.comp (fderiv ℝ f x)) x at h
  change fderiv ℝ (periodicTerminalWeightedAnnularPressure O g c) x (basis i) = _
  rw [h.fderiv]
  change (complexSpatialDerivative i (scalarPolynomial O
    (fun k => (g k : ℂ) * fourierPressure c k)) x).re = _
  rw [scalarPolynomial_partial]
  unfold periodicTerminalWeightedSectionRead periodicTerminalSectionRead
  apply congrArg Complex.re
  unfold scalarPolynomial
  apply Finset.sum_congr rfl
  intro k _
  change ((frequencyUnit * (k i : ℂ)) * ((g k : ℂ) * pressureMode k (fullConvection c c k))) *
    modeCharacter k x = _
  rw [show (frequencyUnit * (k i : ℂ)) * ((g k : ℂ) * pressureMode k (fullConvection c c k)) =
    (g k : ℂ) * ((frequencyUnit * (k i : ℂ)) * pressureMode k (fullConvection c c k)) by ring,
    pressureMode_gradient]
  change _ = ((g k : ℂ) * (fullProjectedConvection c c k - fullConvection c c k) i) * modeCharacter k x
  rw [fullProjectedConvection_eq_leray]
  rfl

theorem periodicTerminalWeightedSectionRead_viscous_eq_spatialLaplacian
    (ν : ℝ) (O : Finset WaveVector) (g : WaveVector → ℝ)
    (c : WaveVector → ComplexVelocity) (x : Space) :
    periodicTerminalWeightedSectionRead O g (fun k => -(viscousRate ν k : ℂ) • c k) x =
      ν • spatialLaplacian (periodicTerminalWeightedSectionRead O g c) x := by
  unfold periodicTerminalWeightedSectionRead
  have heq : (fun k => (g k : ℂ) • (-(viscousRate ν k : ℂ) • c k)) =
      fun k => -(viscousRate ν k : ℂ) • ((g k : ℂ) • c k) :=
    funext fun k => smul_comm _ _ _
  rw [heq, periodicTerminalSectionRead_viscous_eq_spatialLaplacian]

/-- The weighted mode equation has weighted viscosity, pressure and
    full convection, with every source using the original velocity. -/
theorem periodicTerminalWeightedSectionRead_fourierRhs_eq
    (ν : ℝ) (O : Finset WaveVector) (g : WaveVector → ℝ)
    (c : WaveVector → ComplexVelocity) (x : Space) :
    periodicTerminalWeightedSectionRead O g (fourierRhs ν c) x =
      ν • spatialLaplacian (periodicTerminalWeightedSectionRead O g c) x -
        spatialGradient (periodicTerminalWeightedAnnularPressure O g c) x -
        periodicTerminalWeightedSectionRead O g (fullConvection c c) x := by
  rw [← periodicTerminalWeightedSectionRead_viscous_eq_spatialLaplacian,
    spatialGradient_periodicTerminalWeightedAnnularPressure, ← periodicTerminalWeightedSectionRead_sub,
    ← periodicTerminalWeightedSectionRead_sub]
  congr 1
  funext k i
  simp only [fourierRhs, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
  ring

#print axioms spatialGradient_periodicTerminalWeightedAnnularPressure
#print axioms periodicTerminalWeightedSectionRead_fourierRhs_eq

end NavierStokes
