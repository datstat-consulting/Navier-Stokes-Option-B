import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicAffineShellPressureGauge
import AffineMovingBesselAntiWick

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 1500000 in
/-- Represent a compact cutoff-pressure gradient before applying any
    mask. Its negative-order Fourier coordinate is longitudinal. -/
theorem exists_affineCompactPressureGradient_packet
    (q : Space → ℝ) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (σ : ℝ) :
    ∃ r : Packet,
      (∀ᵐ y ∂vol, r y = complexAffineVelocity ((-σ) • spatialGradient q (chart y))) ∧
      ∀ D : C³ ≃L[ℂ] C³,
        affineBesselLerayCoordinate D (negativeBesselSnapshot 3 (by norm_num) r) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_affineCutoffGradient_schwartz (q ∘ chart) (hq.comp chart.contDiff)
    (hqc.comp_homeomorph chart.toHomeomorph)
  let g := schwartzPressureGradient φ
  have hqChart : (q ∘ chart) ∘ chart.symm = q := by
    funext x
    simp only [Function.comp_apply, chart.apply_symm_apply]
  have hg (y : V) : g y = complexAffineVelocity (spatialGradient q (chart y)) := by
    simpa only [g, hqChart, spatialGradient, coordinateDerivative] using hφ y
  let r : Packet := (-σ) • g.toLp 2 vol
  refine ⟨r, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul (-σ) (g.toLp 2 vol), g.coeFn_toLp 2 vol] with y hy hy'
    change ((-σ) • g.toLp 2 vol) y = complexAffineVelocityCLM ((-σ) • spatialGradient q (chart y))
    rw [hy, Pi.smul_apply, hy', hg, map_smul]
    rfl
  · intro D
    have hLeray : affinePhysicalLeray D r = 0 := by
      rw [show r = (-σ) • (schwartzPressureGradient φ).toLp 2 vol from rfl,
        map_smul, affinePhysicalLeray_schwartzPressureGradient, smul_zero]
    rw [affineBesselLerayCoordinate_negativeBesselSnapshot, hLeray]
    exact map_zero (@negativeBesselSnapshotCLM C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num))

set_option maxHeartbeats 3800000 in
/-- The signed cutoff-pressure gradient on the original periodic output
    section has an exact spatial packet. Its order-minus-three coordinate
    vanishes under the projected moving mask. -/
theorem exists_periodicTerminalAnnularCutoffPressure_packet
    (O : Finset WaveVector) (scale : ℝˣ) (origin t : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (u : Velocity)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let Q : Pressure := fun z => χ (chart.symm z.1) * P z
    let σ := (scale : ℝ)⁻¹ ^ 2
    ∃ r : Packet,
      (∀ᵐ y ∂vol, r y = complexAffineVelocity ((-σ) • spatialPressureGradient Q (chart y, t))) ∧
      ∀ (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
        (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
        (D : C³ ≃L[ℂ] C³) (m : ℕ),
        movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet D m
          (negativeBesselSnapshot 3 (by norm_num) r) = 0 := by
  intro clock B P Q σ
  let q (x : Space) := Q (x, t)
  let c := velocityFourierCoeff (fun x => u (x, clock t))
  have hP : ContDiff ℝ ∞ (periodicTerminalAnnularPressure O c) :=
    Complex.reCLM.contDiff.comp (smooth_scalarPolynomial O (fourierPressure c))
  have hPos : ContDiff ℝ ∞ (fun x : Space => B t x + center t) :=
    (B t).contDiff.add contDiff_const
  have hq : ContDiff ℝ ∞ q := (hχ.comp chart.symm.contDiff).mul (hP.comp hPos)
  have hqc : HasCompactSupport q := (hχc.comp_homeomorph chart.symm.toHomeomorph).mul_right
  obtain ⟨r, hr, hInner⟩ := exists_affineCompactPressureGradient_packet q hq hqc σ
  refine ⟨r, hr, fun ψ hψ A hdet D m => ?_⟩
  simp only [movingProjectedNegativeBesselAntiWick, ContinuousLinearMap.comp_apply, hInner D, map_zero]

#print axioms exists_periodicTerminalAnnularCutoffPressure_packet

end NavierStokes
