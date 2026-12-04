import EuclideanPressureHeatKernel
import Mathlib.Analysis.Fourier.Convolution

/-!
# Gaussian convolution of integrable fields

Multiplicativity of the Fourier character reduces the convolution identity
to the integral of a convolution. The argument applies to integrable
representatives of stresses formed from square-integrable fields.
-/

open Filter MeasureTheory
open scoped Convolution FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The multiplier formula for scalar convolution with an integrable vector field. -/
theorem fourier_smul_convolution_of_integrable {f : V → ℂ} {g : V → F}
    (hf : Integrable f) (hg : Integrable g) (ξ : V) :
    𝓕 (f ⋆[ContinuousLinearMap.lsmul ℂ ℂ, vol] g) ξ = 𝓕 f ξ • 𝓕 g ξ := by
  let χ (x : V) : ℂ := (↑(𝐞 (-⟪x, ξ⟫_ℝ)) : ℂ)
  let B : ℂ →L[ℂ] F →L[ℂ] F := ContinuousLinearMap.lsmul ℂ ℂ
  have hinner : Continuous (fun x : V => ⟪x, ξ⟫_ℝ) :=
    (innerSL ℝ ξ).continuous.congr fun x => (real_inner_comm ξ x).symm
  have hχ : Continuous χ := continuous_subtype_val.comp (Real.continuous_fourierChar.comp hinner.neg)
  have hχnorm (x : V) : ‖χ x‖ ≤ 1 := (Circle.norm_coe _).le
  have hfχ : Integrable (fun x => χ x • f x) := hf.bdd_smul (𝕜 := ℂ) 1 hχ.aestronglyMeasurable (.of_forall hχnorm)
  have hgχ : Integrable (fun x => χ x • g x) := hg.bdd_smul (𝕜 := ℂ) 1 hχ.aestronglyMeasurable (.of_forall hχnorm)
  have hmul (x y : V) : χ x * χ (y - x) = χ y := by
    dsimp only [χ]
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← neg_add, ← inner_add_left,
      show x + (y - x) = y by abel]
  have hconv (y : V) : χ y • (f ⋆[B, vol] g) y =
      ((fun x => χ x • f x) ⋆[B, vol] (fun x => χ x • g x)) y := by
    change χ y • (∫ x, f x • g (y - x)) =
      ∫ x, (χ x * f x) • (χ (y - x) • g (y - x))
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_smul, smul_smul, show χ y * f x = (χ x * f x) * χ (y - x) by
      rw [mul_right_comm, hmul]]
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  change (∫ y, χ y • (f ⋆[B, vol] g) y) = (∫ x, χ x • f x) • (∫ x, χ x • g x)
  simp_rw [hconv]
  exact integral_convolution B hfχ hgχ

/-- Gaussian convolution leaves an integrable representative for the smoothed field. -/
noncomputable def gaussianSmoothingL1 {t : ℝ} (ht : 0 < t) (q : Lp F 1 vol) : Lp F 1 vol :=
  let f := (fun x => (euclideanPressureHeatKernel t x : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, vol] (q : V → F)
  let hf : Integrable f := (integrable_euclideanPressureHeatKernel_complex ht).integrable_convolution _
    (memLp_one_iff_integrable.mp (Lp.memLp q))
  (memLp_one_iff_integrable.mpr hf).toLp f

omit [CompleteSpace F] in
theorem coeFn_gaussianSmoothingL1 {t : ℝ} (ht : 0 < t) (q : Lp F 1 vol) :
    (gaussianSmoothingL1 ht q : V → F) =ᵐ[vol]
      (fun x => (euclideanPressureHeatKernel t x : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, vol] (q : V → F) :=
  (memLp_one_iff_integrable.mpr
    ((integrable_euclideanPressureHeatKernel_complex ht).integrable_convolution _
      (memLp_one_iff_integrable.mp (Lp.memLp q)))).coeFn_toLp

theorem fourier_gaussianSmoothingL1 {t : ℝ} (ht : 0 < t) (q : Lp F 1 vol) (ξ : V) :
    𝓕 (gaussianSmoothingL1 ht q : V → F) ξ =
      Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) • 𝓕 (q : V → F) ξ := by
  rw [Real.fourier_congr_ae (coeFn_gaussianSmoothingL1 ht q),
    fourier_smul_convolution_of_integrable (integrable_euclideanPressureHeatKernel_complex ht)
      (memLp_one_iff_integrable.mp (Lp.memLp q)), fourier_euclideanPressureHeatKernel ht]

end

end NavierStokes
