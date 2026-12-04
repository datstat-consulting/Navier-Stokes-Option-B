import PeriodicLowFrequencyCutoffResidual
import PeriodicAffineLowCutoffMomentum

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private noncomputable def toComplex : Space →L[ℝ] C³ :=
  ({ toFun := complexAffineVelocity
     map_add' := by
       intro u v
       apply PiLp.ext
       intro j
       exact Complex.ofReal_add (u j) (v j)
     map_smul' := by
       intro c u
       apply PiLp.ext
       intro j
       change Complex.ofReal (c * u j) = c • Complex.ofReal (u j)
       rw [Complex.ofReal_mul, Complex.real_smul] } : Space →ₗ[ℝ] C³).toContinuousLinearMap

set_option maxHeartbeats 5000000 in
/-- The Schwartz transport used by the annular generator is the cutoff
    periodic Taylor transport from the pointwise one-form equation. -/
theorem periodicLowCutoffTaylor_schwartzTransport_eq
    (scale M : ℝ) (F : Space ≃L[ℝ] Space) (center : Space) (w : Space → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (v : Space → Space) (hv : ContDiff ℝ 1 v) (f : 𝓢(V, C³))
    (hf : ∀ y, f y = complexAffineVelocity (v (chart y))) (y : V) :
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M F center w
    let low := parabolicAffineRemainderDrift scale F (periodicLowFrequencyVelocity M w) center
    schwartzDriftTransport q f y =
      complexAffineVelocity (fderiv ℝ v (chart y) (χ y • low (chart y))) := by
  intro q low
  have hq (i : Fin 3) : q i y = χ y * (chart.symm (low (chart y))) i :=
    periodicLowCutoffTaylorCoefficients_apply χ hχ hc scale M F center w i y
  have hvsum : (∑ i : Fin 3, q i y • e i) = chart.symm (χ y • low (chart y)) := by
    let v₀ := chart.symm (χ y • low (chart y))
    have hv₀ (i : Fin 3) : q i y = v₀ i := by
      change q i y = (chart.symm (χ y • low (chart y))) i
      rw [map_smul]
      exact hq i
    calc
      _ = ∑ i : Fin 3, v₀ i • e i := Finset.sum_congr rfl fun i _ => by rw [hv₀ i]
      _ = v₀ := by
        simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v₀
  have hfEq : (f : V → C³) = fun x => toComplex (v (chart x)) := funext hf
  have hder : fderiv ℝ (f : V → C³) y =
      toComplex.comp ((fderiv ℝ v (chart y)).comp chart.toContinuousLinearMap) := by
    rw [hfEq]
    exact (toComplex.hasFDerivAt.comp y
      ((hv.differentiable one_ne_zero (chart y)).hasFDerivAt.comp y chart.hasFDerivAt)).fderiv
  change (∑ i : Fin 3, schwartzCoefficientMul (q i) (∂ₛ (e i) f)) y = _
  simp only [SchwartzMap.sum_apply, schwartzCoefficientMul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hlin : (∑ i : Fin 3, q i y • fderiv ℝ (f : V → C³) y (e i)) =
      fderiv ℝ (f : V → C³) y (∑ i : Fin 3, q i y • e i) := by
    rw [map_sum]
    simp only [map_smul]
  rw [hlin, hvsum, hder]
  change complexAffineVelocity (fderiv ℝ v (chart y) (chart (chart.symm (χ y • low (chart y))))) = _
  rw [chart.apply_symm_apply]

set_option maxHeartbeats 5000000 in
/-- The positive Sobolev-coordinate drift operator realizes the same
    periodic cutoff transport on an L² Schwartz packet. -/
theorem periodicLowCutoffTaylor_physicalTransport_eq
    (scale M : ℝ) (F : Space ≃L[ℝ] Space) (center : Space) (w : Space → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (v : Space → Space) (hv : ContDiff ℝ 1 v) (f : 𝓢(V, C³))
    (hf : ∀ y, f y = complexAffineVelocity (v (chart y))) {z : Packet}
    (hz : RepresentsFourierSobolev 1 (f.toLp 2 (volume : Measure V)) z) :
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M F center w
    physicalBesselSchwartzDrift 1 le_rfl q z = (schwartzDriftTransport q f).toLp 2 (volume : Measure V) ∧
      ∀ y, schwartzDriftTransport q f y = complexAffineVelocity
        (fderiv ℝ v (chart y) (χ y •
          parabolicAffineRemainderDrift scale F (periodicLowFrequencyVelocity M w) center (chart y))) := by
  intro q
  exact ⟨physicalBesselSchwartzDrift_apply_schwartz le_rfl q f hz,
    periodicLowCutoffTaylor_schwartzTransport_eq scale M F center w χ hχ hc v hv f hf⟩

end NavierStokes
