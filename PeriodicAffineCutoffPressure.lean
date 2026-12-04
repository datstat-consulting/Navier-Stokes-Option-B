import AffineSchwartzPressureGradient
import PeriodicAffineCutoffMomentumTransport

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 6000000 in
/-- The cutoff pressure from the periodic one-form equation has a
    Schwartz gradient annihilated by the affine Leray projection. -/
theorem SolvesOn.exists_periodicCutoffPressure_affineLeray_zero
    {T ν τ origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let P := affinePressure clock center B p
    let Q : Pressure := fun z => χ (chart.symm z.1) * P z
    ∃ (φ : 𝓢(V, ℂ)) (g : 𝓢(V, C³)),
      (∀ y, φ y = (Q (chart y, τ) : ℂ)) ∧
      (∀ y, g y = complexAffineVelocity (spatialPressureGradient Q (chart y, τ))) ∧
      affinePhysicalLeray (affineFrameInverseTranspose (F τ)) (g.toLp 2 (volume : Measure V)) = 0 := by
  intro clock B P Q
  have hpos : ContDiff ℝ ∞ (fun x : Space => B τ x + center τ) :=
    (B τ).contDiff.add contDiff_const
  have hP : ContDiff ℝ ∞ (fun x : Space => P (x, τ)) :=
    (smooth_space_slice hu.pressureSmooth ht).comp hpos
  have hQ : ContDiff ℝ ∞ (fun x : Space => Q (x, τ)) :=
    (hχ.comp chart.symm.contDiff).mul hP
  let a (y : V) : ℂ := (P (chart y, τ) : ℂ)
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp (hP.comp chart.contDiff)
  let φ : 𝓢(V, ℂ) := hc.smul_right.toSchwartzMap (hχ.smul ha)
  have hφ (y : V) : φ y = (Q (chart y, τ) : ℂ) := by
    change χ y • (P (chart y, τ) : ℂ) = (χ (chart.symm (chart y)) * P (chart y, τ) : ℝ)
    rw [chart.symm_apply_apply, Complex.real_smul, ← Complex.ofReal_mul]
  have hφfun : (φ : V → ℂ) = fun y => (Q (chart y, τ) : ℂ) := funext hφ
  let g := schwartzPressureGradient φ
  have hg (y : V) : g y = complexAffineVelocity (spatialPressureGradient Q (chart y, τ)) := by
    apply PiLp.ext
    intro i
    change schwartzPressureGradient φ y i = _
    rw [schwartzPressureGradient_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hφfun]
    have hd : HasFDerivAt (fun z : V => (Q (chart z, τ) : ℂ))
        (Complex.ofRealCLM.comp ((fderiv ℝ (fun x : Space => Q (x, τ)) (chart y)).comp
          chart.toContinuousLinearMap)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y
        (((hQ.differentiable (by simp) (chart y)).hasFDerivAt).comp y chart.hasFDerivAt)
    rw [hd.fderiv]
    have hb : chart (e i) = basis i := by rw [EuclideanSpace.basisFun_apply]; rfl
    change (fderiv ℝ (fun x : Space => Q (x, τ)) (chart y) (chart (e i)) : ℂ) = _
    rw [hb]
    rfl
  exact ⟨φ, g, hφ, hg, affinePhysicalLeray_schwartzPressureGradient _ φ⟩

end NavierStokes
