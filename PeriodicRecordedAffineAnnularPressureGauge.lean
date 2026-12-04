import PeriodicRecordedAffineAnnularSplit
import PeriodicAffineShellPressureGauge

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

/-- The full gradient of the annular cutoff pressure has zero projected
    pairing. Its physical pressure-shell term stays in the source equation. -/
theorem integrable_and_integral_periodicTerminalAnnularCutoffPressure_zero
    (O : Finset WaveVector) (scale : ℝˣ) (origin τ : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (u : Velocity)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (D : C³ ≃L[ℂ] C³) (z : Packet) (Ψ : V → C³)
    (hΨ : Ψ =ᵐ[vol] ((affinePhysicalLeray D).adjoint z : V → C³)) :
    let B := parabolicFrame (fun _ => scale) F
    let pO : Pressure := fun q => periodicTerminalAnnularPressure O (velocityFourierCoeff (fun x => u (x, q.2))) q.1
    let P := affinePressure (physicalTime scale origin) center B pO
    let Q : Pressure := fun q => χ (chart.symm q.1) * P q
    let f (y : V) := dotVelocity (complexPacketRealVelocity (Ψ y)) (spatialPressureGradient Q (chart y, τ))
    Integrable f vol ∧ (∫ y, f y) = 0 := by
  intro B pO P Q f
  let q (y : V) := Q (chart y, τ)
  let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
  have hP0 : ContDiff ℝ ∞ (periodicTerminalAnnularPressure O c) :=
    Complex.reCLM.contDiff.comp (smooth_scalarPolynomial O (fourierPressure c))
  have hpos : ContDiff ℝ ∞ (fun y : V => B τ (chart y) + center τ) :=
    ((B τ).contDiff.comp chart.contDiff).add contDiff_const
  have hqeq : q = fun y : V => χ y * periodicTerminalAnnularPressure O c (B τ (chart y) + center τ) := by
    funext y
    simp only [q, Q, chart.symm_apply_apply]
    rfl
  have hq : ContDiff ℝ ∞ q := hqeq ▸ hχ.mul (hP0.comp hpos)
  have hqc : HasCompactSupport q := hqeq ▸ hc.mul_right
  have hpair := integrable_and_integral_affineCutoffGradient_lerayAdjoint_zero D q hq hqc z Ψ hΨ
  have hfun : (q ∘ chart.symm) = fun x => Q (x, τ) := by
    funext x
    simp only [Function.comp_apply, q, chart.apply_symm_apply]
  simpa only [f, hfun, spatialPressureGradient, spatialFDeriv] using hpair

end NavierStokes
