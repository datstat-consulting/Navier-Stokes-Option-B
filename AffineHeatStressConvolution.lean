import AffineHeatStress
import EuclideanHeatConvolution

/-!
# Gaussian convolution in the affine stress coordinate

The Gaussian acts on the integrable tensor before the affine divergence
and Leray projection. This gives the same Fourier coordinate as applying
the heat multiplier to the projected divergence.
-/

open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 1 vol

private theorem fourier_compLpL_one
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (q : Lp E 1 vol) (ξ : V) :
    𝓕 (L.compLpL 1 vol q : V → F) ξ = L (𝓕 (q : V → E) ξ) := by
  let χ (x : V) : ℂ := (↑(𝐞 (-⟪x, ξ⟫_ℝ)) : ℂ)
  have hinner : Continuous (fun x : V => ⟪x, ξ⟫_ℝ) :=
    (innerSL ℝ ξ).continuous.congr fun x => (real_inner_comm ξ x).symm
  have hχ : Continuous χ := continuous_subtype_val.comp (Real.continuous_fourierChar.comp hinner.neg)
  have hq : Integrable (q : V → E) := memLp_one_iff_integrable.mp (Lp.memLp q)
  have hχq : Integrable (fun x => χ x • q x) :=
    hq.bdd_smul (𝕜 := ℂ) 1 hχ.aestronglyMeasurable (.of_forall fun x => (Circle.norm_coe _).le)
  rw [Real.fourier_congr_ae (L.coeFn_compLpL q), Real.fourier_eq, Real.fourier_eq]
  change (∫ x, χ x • L (q x)) = L (∫ x, χ x • q x)
  rw [← L.integral_comp_comm hχq]
  simp only [map_smul]

private theorem heatRealSmul_eq_complex (a : ℝ) (b : C³) : a • b = (a : ℂ) • b := by
  ext i
  exact Complex.real_smul

theorem heatFourierMultiplier_affineBesselLerayCoordinate_commute
    (h : ℝ) (G : C³ ≃L[ℂ] C³) (b : Packet) :
    heatFourierMultiplier h (affineBesselLerayCoordinate G b) =
      affineBesselLerayCoordinate G (heatFourierMultiplier h b) := by
  apply Lp.ext
  filter_upwards [coeFn_heatFourierMultiplier h (affineBesselLerayCoordinate G b),
    coeFn_heatFourierMultiplier h b, coeFn_affineBesselLerayCoordinate G b,
    coeFn_affineBesselLerayCoordinate G (heatFourierMultiplier h b)] with ξ hHP hH hP hPH
  rw [hHP, hPH, hH, hP, heatRealSmul_eq_complex, heatRealSmul_eq_complex, map_smul]

private theorem heatFourierMultiplier_besselStressColumn
    {h : ℝ} (hh : 0 < h) (i : Fin 3) (S : Stress) :
    heatFourierMultiplier h (besselFluxDerivativeL1 i ((affineStressColumn i).compLpL 1 vol S)) =
      besselFluxDerivativeL1 i ((affineStressColumn i).compLpL 1 vol
        (gaussianSmoothingL1 (show 0 < h ^ 2 by positivity) S)) := by
  let L := affineStressColumn i
  let H := gaussianSmoothingL1 (show 0 < h ^ 2 by positivity) S
  let F := besselFluxDerivativeL1 i (L.compLpL 1 vol S)
  apply Lp.ext
  filter_upwards [coeFn_heatFourierMultiplier h F, coeFn_besselFluxDerivativeL1 i (L.compLpL 1 vol S),
    coeFn_besselFluxDerivativeL1 i (L.compLpL 1 vol H)] with ξ hHF hF hS
  change heatFourierMultiplier h F ξ = besselFluxDerivativeL1 i (L.compLpL 1 vol H) ξ
  have hFourier : 𝓕 (H : V → ComplexPressureStress) ξ = (heatSymbol h ξ : ℂ) • 𝓕 (S : V → ComplexPressureStress) ξ := by
    dsimp only [H]
    rw [fourier_gaussianSmoothingL1, ← fourier_euclideanPressureHeatKernel (by positivity : 0 < h ^ 2),
      fourier_heatKernel_eq_heatSymbol hh]
  rw [hHF, hF, hS, fourier_compLpL_one L S, fourier_compLpL_one L H, hFourier, map_smul,
    heatRealSmul_eq_complex]
  exact smul_comm _ _ _

theorem heatFourierMultiplier_affineBesselStressDivergenceL1
    {h : ℝ} (hh : 0 < h) (G : C³ ≃L[ℂ] C³) (S : Stress) :
    heatFourierMultiplier h (affineBesselStressDivergenceL1 G S) =
      affineBesselStressDivergenceL1 G (gaussianSmoothingL1 (show 0 < h ^ 2 by positivity) S) := by
  change heatFourierMultiplier h (affineBesselLerayCoordinate G (besselStressDivergenceL1 S)) =
    affineBesselLerayCoordinate G (besselStressDivergenceL1 (gaussianSmoothingL1 _ S))
  rw [heatFourierMultiplier_affineBesselLerayCoordinate_commute]
  congr 1
  simp only [besselStressDivergenceL1, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => heatFourierMultiplier_besselStressColumn hh i S

/-- The spectral residual is the reweighted affine divergence of the
    Gaussian-smoothed stress minus the stress of the smoothed velocity. -/
theorem affineAnnularHeatStress_eq_stress_difference (U : Packet →L[ℝ] Packet)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) {h : ℝ} (hh : 0 < h) (u : Packet) :
    let w := heatVelocity h u
    affineAnnularHeatStress U G gInv h u =
      U (affineBesselStressDivergenceL1 G
        (gaussianSmoothingL1 (show 0 < h ^ 2 by positivity) (velocityPressureStressL1 u (gInv.compLpL 2 vol u)) -
          velocityPressureStressL1 w (gInv.compLpL 2 vol w))) := by
  dsimp only [affineAnnularHeatStress, affineBesselConvectionL1]
  rw [heatFourierMultiplier_affineBesselStressDivergenceL1 hh, map_sub (affineBesselStressDivergenceL1 G)]

end NavierStokes
