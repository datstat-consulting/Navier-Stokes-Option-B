import AffineBesselLeray
import AffineSobolevLocalization

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private theorem ae_fourier_schwartzPartial (i : Fin 3) (φ : 𝓢(V, ℂ)) :
    ((𝓕 ((∂ₛ (e i) φ).toLp 2 vol) : Lp ℂ 2 vol) : V → ℂ) =ᵐ[vol]
      fun ξ => besselPartialDerivativeSymbol i ξ • (𝓕 (φ.toLp 2 vol) : Lp ℂ 2 vol) ξ := by
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  have ht : Function.HasTemperateGrowth (fun ξ : V => ⟪ξ, e i⟫_ℝ) := by
    let A : V →L[ℝ] ℝ := innerSL ℝ (e i)
    rw [show (fun ξ : V => ⟪ξ, e i⟫_ℝ) = (A : V → ℝ) from
      funext fun ξ => (real_inner_comm ξ (e i)).symm]
    exact A.hasTemperateGrowth
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (∂ₛ (e i) φ)) 2 vol,
    SchwartzMap.coeFn_toLp (𝓕 φ) 2 vol] with ξ hξ hφξ
  rw [hξ, hφξ, SchwartzMap.fourier_lineDerivOp_eq]
  change (2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ (fun x => ⟪x, e i⟫_ℝ) (𝓕 φ) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply ht]
  change (2 * Real.pi * Complex.I) • (⟪ξ, e i⟫_ℝ • (𝓕 φ) ξ) = _
  simp only [besselPartialDerivativeSymbol, Complex.real_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 5000000 in
/-- A Schwartz pressure gradient has a Fourier vector parallel to the
    frequency covector, with the derivative factor from the Fourier convention. -/
theorem ae_fourier_schwartz_pressure_gradient
    (φ : 𝓢(V, ℂ)) (g : 𝓢(V, C³))
    (hg : ∀ i y, g y i = (∂ₛ (e i) φ) y) :
    ∀ᵐ ξ ∂vol, (𝓕 (g.toLp 2 vol) : Packet) ξ =
      ((2 * Real.pi * Complex.I) * (𝓕 (φ.toLp 2 vol) : Lp ℂ 2 vol) ξ) •
        affineFrequencyCovector ξ := by
  have hcomponents (i : Fin 3) : ∀ᵐ ξ ∂vol,
      (𝓕 (g.toLp 2 vol) : Packet) ξ i =
        besselPartialDerivativeSymbol i ξ * (𝓕 (φ.toLp 2 vol) : Lp ℂ 2 vol) ξ := by
    let A : C³ →L[ℂ] ℂ := EuclideanSpace.proj i
    have hA : A.compLpL 2 vol (g.toLp 2 vol) = (∂ₛ (e i) φ).toLp 2 vol := by
      apply Lp.ext
      filter_upwards [A.coeFn_compLpL (g.toLp 2 vol), g.coeFn_toLp 2 vol,
        (∂ₛ (e i) φ).coeFn_toLp 2 vol] with y hAy hgy hφy
      rw [hAy, hgy, hφy]
      exact hg i y
    have hF : A.compLpL 2 vol (𝓕 (g.toLp 2 vol) : Packet) =
        (𝓕 ((∂ₛ (e i) φ).toLp 2 vol) : Lp ℂ 2 vol) := by
      rw [← fourier_compLpL A (g.toLp 2 vol), hA]
    filter_upwards [A.coeFn_compLpL (𝓕 (g.toLp 2 vol) : Packet),
      ae_fourier_schwartzPartial i φ] with ξ hAξ hpartial
    rw [hF] at hAξ
    change (𝓕 ((∂ₛ (e i) φ).toLp 2 vol) : Lp ℂ 2 vol) ξ =
      (𝓕 (g.toLp 2 vol) : Packet) ξ i at hAξ
    exact hAξ.symm.trans hpartial
  filter_upwards [ae_all_iff.mpr hcomponents] with ξ hξ
  apply PiLp.ext
  intro i
  have hi : ⟪ξ, e i⟫_ℝ = ξ.ofLp i :=
    (real_inner_comm _ _).trans (((e).repr_apply_apply ξ i).symm.trans
      (EuclideanSpace.basisFun_repr (Fin 3) ℝ ξ i))
  rw [hξ i]
  change besselPartialDerivativeSymbol i ξ * _ =
    ((2 * Real.pi * Complex.I) * _) * (ξ i : ℂ)
  rw [besselPartialDerivativeSymbol, hi]
  ring

set_option maxHeartbeats 5000000 in
/-- The physical affine Leray projection annihilates a Schwartz pressure
    gradient whose components are the derivatives of one scalar field. -/
theorem affinePhysicalLeray_schwartz_pressure_gradient
    (D : C³ ≃L[ℂ] C³) (φ : 𝓢(V, ℂ)) (g : 𝓢(V, C³))
    (hg : ∀ i y, g y i = (∂ₛ (e i) φ) y) :
    affinePhysicalLeray D (g.toLp 2 vol) = 0 := by
  have hzero : affineBesselLerayCoordinate D (𝓕 (g.toLp 2 vol)) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_affineBesselLerayCoordinate D (𝓕 (g.toLp 2 vol)),
      ae_fourier_schwartz_pressure_gradient φ g hg, Lp.coeFn_zero C³ 2 vol] with ξ hP hfreq h0
    rw [hP, h0]
    rw [hfreq, map_smul, affineBesselLeraySymbol_kills_pressure, smul_zero]
    rfl
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affinePhysicalLeray D (g.toLp 2 vol)) : Packet) = 𝓕 (0 : Packet)
  rw [fourier_affinePhysicalLeray]
  change affineBesselLerayCoordinate D (𝓕 (g.toLp 2 vol)) =
    (Lp.fourierTransformₗᵢ V C³) (0 : Packet)
  simpa only [map_zero] using hzero

end NavierStokes
