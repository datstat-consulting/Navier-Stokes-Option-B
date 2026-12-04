import PeriodicRecordedAffineAnnularEquation

open Set
open scoped ContDiff

namespace NavierStokes

/-- The real annular pressure, with the Fourier pressure of the original
    velocity on every retained mode. -/
noncomputable def periodicTerminalAnnularPressure
    (O : Finset WaveVector) (c : WaveVector → ComplexVelocity) (x : Space) : ℝ :=
  (scalarPolynomial O (fourierPressure c) x).re

theorem spatialGradient_periodicTerminalAnnularPressure
    (O : Finset WaveVector) (c : WaveVector → ComplexVelocity) (x : Space) :
    spatialGradient (periodicTerminalAnnularPressure O c) x = periodicTerminalSectionRead O
      (fun k => fullProjectedConvection c c k - fullConvection c c k) x := by
  funext i
  let f := scalarPolynomial O (fourierPressure c)
  have hf : HasFDerivAt f (fderiv ℝ f x) x :=
    ((smooth_scalarPolynomial _ _).differentiable (by simp) x).hasFDerivAt
  have h := Complex.reCLM.hasFDerivAt.comp x hf
  change HasFDerivAt (periodicTerminalAnnularPressure O c) (Complex.reCLM.comp (fderiv ℝ f x)) x at h
  rw [show spatialGradient (periodicTerminalAnnularPressure O c) x i =
    (fderiv ℝ (periodicTerminalAnnularPressure O c) x) (basis i) from rfl, h.fderiv]
  change (complexSpatialDerivative i (scalarPolynomial O (fourierPressure c)) x).re = _
  rw [scalarPolynomial_partial]
  unfold periodicTerminalSectionRead
  apply congrArg Complex.re
  unfold scalarPolynomial
  apply Finset.sum_congr rfl
  intro k _
  change ((frequencyUnit * (k i : ℂ)) * pressureMode k (fullConvection c c k)) * modeCharacter k x = _
  rw [pressureMode_gradient]
  change _ = (fullProjectedConvection c c k - fullConvection c c k) i * modeCharacter k x
  rw [fullProjectedConvection_eq_leray]
  rfl

/-- The mode equation retains the pressure gradient and the original velocity
    product, both projected onto exactly the terminal section. -/
theorem periodicTerminalSectionRead_fourierRhs_eq
    (ν : ℝ) (O : Finset WaveVector) (c : WaveVector → ComplexVelocity) (x : Space) :
    periodicTerminalSectionRead O (fourierRhs ν c) x =
      periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c k) x -
        spatialGradient (periodicTerminalAnnularPressure O c) x -
        periodicTerminalSectionRead O (fullConvection c c) x := by
  rw [spatialGradient_periodicTerminalAnnularPressure, ← periodicTerminalSectionRead_sub,
    ← periodicTerminalSectionRead_sub]
  congr 1
  funext k i
  simp only [fourierRhs, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
  ring

/-- The low advection commutator is the difference between advecting the
    projected velocity and projecting the low advection of the full velocity. -/
noncomputable def periodicTerminalAnnularLowCommutator
    (O : Finset WaveVector) (low w : Space → Space) (x : Space) : Space :=
  fderiv ℝ (periodicTerminalAnnularVelocity O w) x (low x) -
    periodicTerminalSectionRead O (fullConvection (velocityFourierCoeff low) (velocityFourierCoeff w)) x

/-- The exact high-advection difference from inserting the terminal section
    into the forward velocity. -/
noncomputable def periodicTerminalAnnularHighProjectionError
    (O : Finset WaveVector) (low w : Space → Space) (x : Space) : Space :=
  fderiv ℝ w x (w x - low x) - periodicTerminalSectionRead O
    (fullConvection (velocityFourierCoeff w) (velocityFourierCoeff w) -
      fullConvection (velocityFourierCoeff low) (velocityFourierCoeff w)) x

/-- Adding the original low transport to the projected equation leaves the
    raw high source and both signed projection terms. -/
theorem periodicTerminalSectionRead_fourierRhs_add_low_eq
    (ν : ℝ) (O : Finset WaveVector) (low w : Space → Space) (x : Space) :
    let c := velocityFourierCoeff w
    periodicTerminalSectionRead O (fourierRhs ν c) x +
        fderiv ℝ (periodicTerminalAnnularVelocity O w) x (low x) =
      periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c k) x -
        spatialGradient (periodicTerminalAnnularPressure O c) x - fderiv ℝ w x (w x - low x) +
        periodicTerminalAnnularHighProjectionError O low w x + periodicTerminalAnnularLowCommutator O low w x := by
  intro c
  rw [periodicTerminalSectionRead_fourierRhs_eq]
  unfold periodicTerminalAnnularHighProjectionError periodicTerminalAnnularLowCommutator
  rw [periodicTerminalSectionRead_sub]
  abel

/-- The exact preprojected cutoff equation in the moving chart. The full
    high source is retained and the two projection contributions carry their
    own signs. The relative drift is the actual chart velocity minus the
    transported low velocity. -/
theorem SolvesOn.hasDerivWithinAt_periodicTerminalAnnular_cutoffOneForm_split
    {T ν s τ σ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hs : s < T)
    (O : Finset WaveVector) {clock : ℝ → ℝ} {J : Set ℝ} (hτ : τ ∈ J)
    (hclockMap : MapsTo clock J (Icc 0 s)) (hclock : HasDerivWithinAt clock σ J τ)
    {center : ℝ → Space} {center' : Space} (hcenter : HasDerivWithinAt center center' J τ)
    (B : ℝ → Space ≃L[ℝ] Space) {B' : Space →L[ℝ] Space}
    (hB : HasDerivWithinAt (fun t => (B t).toContinuousLinearMap) B' J τ)
    (χ : Space → ℝ) (low : Space → Space) (y : Space) :
    let v : Velocity := fun z => periodicTerminalAnnularVelocity O (fun x => u (x, z.2)) z.1
    let W := affineOneForm clock center B v
    let X := B τ y + center τ
    let w (x : Space) := u (x, clock τ)
    let c := velocityFourierCoeff w
    let D := fderiv ℝ (periodicTerminalAnnularVelocity O w) X
    let force := periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c k) X -
      spatialGradient (periodicTerminalAnnularPressure O c) X - fderiv ℝ w X (w X - low X) +
      periodicTerminalAnnularHighProjectionError O low w X + periodicTerminalAnnularLowCommutator O low w X
    HasDerivWithinAt (fun t => χ y • W (y, t))
      (χ y • (spatialTranspose B' (v (X, clock τ)) + spatialTranspose (B τ).toContinuousLinearMap
        (σ • force + D (B' y + center' - σ • low X)))) J τ := by
  intro v W X w c D force
  have h := hu.hasDerivWithinAt_periodicTerminalAnnular_cutoffOneForm hν hs O hτ hclockMap hclock hcenter B hB χ y
  have hb : periodicTerminalSectionRead O (fourierRhs ν c) X + D (low X) = force :=
    periodicTerminalSectionRead_fourierRhs_add_low_eq ν O low w X
  have hsplit : σ • periodicTerminalSectionRead O (fourierRhs ν c) X + D (B' y + center') =
      σ • force + D (B' y + center' - σ • low X) := by
    rw [← hb, smul_add, map_sub, map_smul]
    abel
  rw [← hsplit]
  exact h

end NavierStokes
