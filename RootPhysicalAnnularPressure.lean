import AffineAnnularPressureRecovery
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The spatial gradient of the real pressure agrees with the real readout
    of the complex Schwartz gradient, including at every physical point. -/
theorem spatialPressureGradient_realSchwartzSlices
    (p : ℝ → 𝓢(V, ℂ)) (t : ℝ) (y : V) :
    spatialPressureGradient (fun z => (p z.2 (chart.symm z.1)).re) (chart y, t) =
      complexPacketRealVelocity (schwartzPressureGradient (p t) y) := by
  let φ := p t
  have hd : HasFDerivAt (fun x : Space => (φ (chart.symm x)).re)
      (Complex.reCLM.comp ((fderiv ℝ (⇑φ) y).comp chart.symm.toContinuousLinearMap))
      (chart y) := by
    have hφ := φ.hasFDerivAt (chart.symm (chart y))
    rw [chart.symm_apply_apply] at hφ
    exact Complex.reCLM.hasFDerivAt.comp (chart y)
      (hφ.comp (chart y) chart.symm.hasFDerivAt)
  funext i
  change fderiv ℝ (fun x : Space => (φ (chart.symm x)).re) (chart y) (basis i) =
    (schwartzPressureGradient φ y i).re
  rw [hd.fderiv, schwartzPressureGradient_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : chart (EuclideanSpace.basisFun (Fin 3) ℝ i) = basis i := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  change (fderiv ℝ (⇑φ) y (chart.symm (basis i))).re = _
  rw [← he, chart.symm_apply_apply]

set_option maxHeartbeats 4500000 in
/-- A family of annular force differences in the affine pressure kernel has
    a real scalar pressure gradient at each time and spatial point. -/
theorem spatialPressureGradient_eq_of_annularForce_in_affineLerayKernel
    (D : ℝ → C³ ≃L[ℂ] C³) (η : 𝓢(V, ℂ)) (g : ℝ → 𝓢(V, C³))
    (hη : HasCompactSupport (⇑η)) (hzero : (0 : V) ∉ tsupport (⇑η))
    {J : Set ℝ} (hband : ∀ t ∈ J, ∀ ξ, η ξ ≠ 1 → (𝓕 (g t) : 𝓢(V, C³)) ξ = 0)
    (hLeray : ∀ t ∈ J, affinePhysicalLeray (D t) ((g t).toLp 2 vol) = 0) :
    let p (t : ℝ) := affineAnnularPressure (ContinuousLinearEquiv.refl ℂ C³) η (g t)
    let P : Pressure := fun z => (p z.2 (chart.symm z.1)).re
    ∀ t ∈ J, ∀ y : V, spatialPressureGradient P (chart y, t) = complexPacketRealVelocity (g t y) := by
  intro p P t ht y
  have hgradLp : (schwartzPressureGradient (p t)).toLp 2 vol = (g t).toLp 2 vol :=
    annularPressureGradient_eq_of_affinePhysicalLeray_eq_zero
      (D t) η (g t) hη hzero (hband t ht) (hLeray t ht)
  have hgradAe : (schwartzPressureGradient (p t) : V → C³) =ᵐ[vol] (g t : V → C³) := by
    filter_upwards [(schwartzPressureGradient (p t)).coeFn_toLp 2 vol, (g t).coeFn_toLp 2 vol]
      with x hgradx hgx
    rw [hgradLp, hgx] at hgradx
    exact hgradx.symm
  have hgrad := ((schwartzPressureGradient (p t)).continuous.ae_eq_iff_eq vol (g t).continuous).mp hgradAe
  rw [show spatialPressureGradient P (chart y, t) =
      complexPacketRealVelocity (schwartzPressureGradient (p t) y) from
    spatialPressureGradient_realSchwartzSlices p t y]
  exact congrArg complexPacketRealVelocity (congrFun hgrad y)

end NavierStokes
