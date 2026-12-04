import AffineProjectedBesselDiffusion
import AffineLerayTransport
import PeriodicAffineCutoffSchwartz

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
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

private theorem chart_basisFun (i : Fin 3) : chart (EuclideanSpace.basisFun (Fin 3) ℝ i) = basis i := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

private theorem fderiv_complexChart (g : Space → Space) (y d : V)
    (hg : DifferentiableAt ℝ g (chart y)) :
    fderiv ℝ (fun x : V => toComplex (g (chart x))) y d =
      toComplex (fderiv ℝ g (chart y) (chart d)) := by
  have h := (toComplex.hasFDerivAt.comp y (hg.hasFDerivAt.comp y chart.hasFDerivAt)).fderiv
  exact congrArg (fun L : V →L[ℝ] C³ => L d) h

set_option maxHeartbeats 7000000 in
/-- On a smooth real chart field, the constant-frame Schwartz diffusion
    is the complexification of the physical affine diffusion. -/
theorem affineSchwartzDiffusion_eq_chart_affineDiffusion
    (e : Space ≃L[ℝ] Space) (w : Space → Space) (hw : ContDiff ℝ ∞ w)
    (f : 𝓢(V, C³)) (hf : ∀ y, f y = complexAffineVelocity (w (chart y))) (y : V) :
    affineSchwartzDiffusion (affineEuclideanFrame e) f y =
      complexAffineVelocity (affineDiffusion e (fun q => w q.1) (chart y, 0)) := by
  have hfEq : (f : V → C³) = fun x => toComplex (w (chart x)) := funext hf
  have hfirst (d : V) : ((∂ₛ d f : 𝓢(V, C³)) : V → C³) =
      fun x => toComplex (fderiv ℝ w (chart x) (chart d)) := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfEq]
    exact fderiv_complexChart w x d ((hw.differentiable (by simp)) (chart x))
  have hsecond (d : V) (x : V) : (∂ₛ d (∂ₛ d f)) x =
      toComplex (fderiv ℝ (fun r => fderiv ℝ w r (chart d)) (chart x) (chart d)) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfirst]
    have hw' : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
    have hg' : ContDiff ℝ ∞ (fun r => fderiv ℝ w r (chart d)) := hw'.clm_apply contDiff_const
    have hg : Differentiable ℝ (fun r => fderiv ℝ w r (chart d)) := hg'.differentiable (by simp)
    exact fderiv_complexChart _ x d (hg (chart x))
  have hdir (i : Fin 3) : chart ((affineEuclideanFrame e).symm
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) = e.symm (basis i) := by
    change chart (chart.symm (e.symm (chart (EuclideanSpace.basisFun (Fin 3) ℝ i)))) = _
    rw [chart.apply_symm_apply, chart_basisFun]
  change (∑ i : Fin 3, ((∂ₛ ((affineEuclideanFrame e).symm (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (∂ₛ ((affineEuclideanFrame e).symm (EuclideanSpace.basisFun (Fin 3) ℝ i)) f) : 𝓢(V, C³)) y)) = _
  simp only [hsecond, hdir]
  change (∑ i : Fin 3, toComplex (fderiv ℝ (fun r => fderiv ℝ w r (e.symm (basis i)))
      (chart y) (e.symm (basis i)))) =
    toComplex (∑ i : Fin 3, fderiv ℝ (fun r => fderiv ℝ w r (e.symm (basis i)))
      (chart y) (e.symm (basis i)))
  exact (map_sum toComplex _ _).symm

set_option maxHeartbeats 7000000 in
/-- The physical affine diffusion of a smooth compact chart field is
    represented by its order-two Fourier coordinate. -/
theorem affinePhysicalMetricDiffusion_eq_chart_affineDiffusion
    (e : Space ≃L[ℝ] Space) (w : Space → Space) (hw : ContDiff ℝ ∞ w)
    (f : 𝓢(V, C³)) (hf : ∀ y, f y = complexAffineVelocity (w (chart y)))
    {z : Packet} (hz : RepresentsFourierSobolev 2 (f.toLp 2 vol) z) :
    ∀ᵐ y ∂vol, affinePhysicalMetricDiffusion (affineEuclideanFrame e) z y =
      complexAffineVelocity (affineDiffusion e (fun q => w q.1) (chart y, 0)) := by
  rw [affinePhysicalMetricDiffusion_apply_schwartz (affineEuclideanFrame e) f hz]
  filter_upwards [(affineSchwartzDiffusion (affineEuclideanFrame e) f).coeFn_toLp 2 vol] with y hy
  rw [hy, affineSchwartzDiffusion_eq_chart_affineDiffusion e w hw f hf]

end NavierStokes
