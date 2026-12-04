import AffineFarPressureKernel
import PeriodicEuclideanConvolution
import PeriodicPressureFourier
import PeriodicPressureFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Heat kernels for the Euclidean pressure operator

The normalized three-dimensional Gaussian has the heat Fourier multiplier.
Its integral over positive heat times recovers the Newton potential away
from the origin. These identities use the same normalization as the
periodic pressure and the exterior Newton kernel.
-/

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The normalized heat kernel in the three-dimensional Euclidean chart. -/
noncomputable def euclideanPressureHeatKernel (t : ℝ) (x : V) : ℝ :=
  (4 * Real.pi * t) ^ (-(3 / 2) : ℝ) * Real.exp (-(4 * t)⁻¹ * ‖x‖ ^ 2)

theorem continuous_euclideanPressureHeatKernel (t : ℝ) : Continuous (euclideanPressureHeatKernel t) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))

private theorem euclideanPressureHeatKernel_complex_eq_gaussian (t : ℝ) :
    (fun x => (euclideanPressureHeatKernel t x : ℂ)) =
      (↑((4 * Real.pi * t) ^ (-(3 / 2) : ℝ)) : ℂ) •
        (fun x : V => Complex.exp (-(↑((4 * t)⁻¹) : ℂ) * (↑‖x‖ : ℂ) ^ 2)) := by
  funext x
  simp only [euclideanPressureHeatKernel, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow]

theorem integrable_euclideanPressureHeatKernel_complex {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => (euclideanPressureHeatKernel t x : ℂ)) := by
  let b : ℂ := ((4 * t)⁻¹ : ℝ)
  have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)
  rw [euclideanPressureHeatKernel_complex_eq_gaussian]
  apply Integrable.smul
  simpa only [b, zero_mul, add_zero] using h

private theorem fourier_complex_const_mul (c : ℂ) (f : V → ℂ) (ξ : V) :
    𝓕 (fun x => c * f x) ξ = c * 𝓕 f ξ := by
  exact congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ V) f c) ξ

/-- The Fourier transform of the normalized Gaussian is the heat multiplier. -/
theorem fourier_euclideanPressureHeatKernel {t : ℝ} (ht : 0 < t) (ξ : V) :
    𝓕 (fun x => (euclideanPressureHeatKernel t x : ℂ)) ξ =
      Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  let b : ℂ := ((4 * t)⁻¹ : ℝ)
  let c : ℂ := ((4 * Real.pi * t) ^ (-(3 / 2) : ℝ) : ℝ)
  have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
  have hb' : (Real.pi : ℂ) / b = (↑(4 * Real.pi * t) : ℂ) := by
    dsimp only [b]
    push_cast
    rw [div_inv_eq_mul]
    ring
  have hdim : (↑(Module.finrank ℝ V) / 2 : ℂ) = (↑(3 / 2 : ℝ) : ℂ) := by
    norm_num [finrank_euclideanSpace]
  have hbase : 0 < 4 * Real.pi * t := by positivity
  have hc : c * ((Real.pi : ℂ) / b) ^ (↑(Module.finrank ℝ V) / 2 : ℂ) = 1 := by
    rw [hb', hdim, ← Complex.ofReal_cpow hbase.le]
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← Real.rpow_add hbase, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
  have hξ : -(Real.pi : ℂ) ^ 2 * (↑‖ξ‖ : ℂ) ^ 2 / b = -((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [b]
    push_cast
    rw [div_inv_eq_mul]
    ring
  rw [euclideanPressureHeatKernel_complex_eq_gaussian]
  change 𝓕 (fun x : V => c * Complex.exp (-b * (↑‖x‖ : ℂ) ^ 2)) ξ = _
  rw [fourier_complex_const_mul, fourier_gaussian_innerProductSpace hb, ← mul_assoc, hc, one_mul, hξ]

/-- Under a linear change of spatial chart the periodic heat multiplier uses the
    adjoint image of the torus frequency. -/
theorem periodicFourierCoeff_euclideanPressureHeatKernel (L : V →L[ℝ] V) {t : ℝ} (ht : 0 < t)
    {f : Space → ℂ} (hf : Continuous f) (hper : ∀ x i, f (x + basis i) = f x) (k : WaveVector) :
    periodicFourierCoeff (euclideanConvolutionOfPeriodic L (fun y => (euclideanPressureHeatKernel t y : ℂ)) f) k =
      Complex.exp (-((4 * Real.pi ^ 2 * t * ‖L.adjoint (euclideanWaveVector k)‖ ^ 2 : ℝ) : ℂ)) *
        periodicFourierCoeff f k := by
  rw [periodicFourierCoeff_euclideanConvolutionOfPeriodic_eq_fourier L
    (integrable_euclideanPressureHeatKernel_complex ht)
    (Complex.ofRealCLM.continuous.measurable.comp (continuous_euclideanPressureHeatKernel t).measurable) hf hper,
    fourier_euclideanPressureHeatKernel ht]

private theorem inv_image_Ioi_zero : (fun t : ℝ => t⁻¹) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    change 0 < s⁻¹
    exact inv_pos.mpr hs
  · intro ht
    refine ⟨t⁻¹, ?_, inv_inv _⟩
    change 0 < t⁻¹
    exact inv_pos.mpr ht

private theorem inverse_heat_time_kernel (x : V) {s : ℝ} (hs : 0 < s) :
    |-(s ^ 2)⁻¹| • euclideanPressureHeatKernel s⁻¹ x =
      (4 * Real.pi) ^ (-(3 / 2) : ℝ) * (s ^ (-(1 / 2) : ℝ) * Real.exp (-(‖x‖ ^ 2 / 4) * s)) := by
  rw [euclideanPressureHeatKernel, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s)), smul_eq_mul,
    Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) (inv_nonneg.mpr hs.le), Real.inv_rpow hs.le,
    ← Real.rpow_neg hs.le, neg_neg, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le]
  have hexp : -(4 * s⁻¹)⁻¹ * ‖x‖ ^ 2 = -(‖x‖ ^ 2 / 4) * s := by
    rw [mul_inv, inv_inv]
    ring
  rw [hexp]
  calc
    _ = (4 * Real.pi) ^ (-(3 / 2) : ℝ) * ((s ^ (-(2 : ℝ)) * s ^ (3 / 2 : ℝ)) *
      Real.exp (-(‖x‖ ^ 2 / 4) * s)) := by ring
    _ = _ := by rw [← Real.rpow_add hs, show -(2 : ℝ) + 3 / 2 = -(1 / 2) by norm_num]

/-- Integrating the normalized heat kernel over positive time gives the Newton potential
    at every nonzero displacement. -/
theorem integral_euclideanPressureHeatKernel_eq_newtonPotential {x : V} (hx : x ≠ 0) :
    (∫ t in Ioi (0 : ℝ), euclideanPressureHeatKernel t x) = newtonPotential x := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let a := ‖x‖ ^ 2 / 4
  have ha : 0 < a := by dsimp only [a]; positivity
  have hinv (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivWithinAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) (Ioi 0) t :=
    (hasDerivAt_inv (ne_of_gt ht)).hasDerivWithinAt
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hinv
    inv_injective.injOn (fun t => euclideanPressureHeatKernel t x)
  rw [inv_image_Ioi_zero] at hchange
  have hGamma : (∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * Real.exp (-a * s)) =
      a ^ (-(1 / 2) : ℝ) * Real.sqrt Real.pi := by
    have h := integral_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (-1 : ℝ) < -(1 / 2)) ha
    simpa only [Real.rpow_one, div_one, mul_one,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] using h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrtpi := Real.sqrt_pos.2 hpi
  have hcoefficient : (4 * Real.pi) ^ (-(3 / 2) : ℝ) = (4 * Real.pi * (2 * Real.sqrt Real.pi))⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    norm_num
  have haInv : a ^ (-(1 / 2) : ℝ) = 2 / ‖x‖ := by
    dsimp only [a]
    rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg ‖x‖),
      Real.sqrt_sq hnorm.le, show Real.sqrt 4 = 2 by norm_num, inv_div]
  calc
    _ = ∫ s in Ioi (0 : ℝ), |-(s ^ 2)⁻¹| • euclideanPressureHeatKernel s⁻¹ x := hchange
    _ = ∫ s in Ioi (0 : ℝ), (4 * Real.pi) ^ (-(3 / 2) : ℝ) * (s ^ (-(1 / 2) : ℝ) * Real.exp (-a * s)) := by
      apply integral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => inverse_heat_time_kernel x hs
    _ = _ := by
      rw [integral_const_mul, hGamma, hcoefficient, haInv, newtonPotential]
      field_simp [hpi.ne', hsqrtpi.ne', hnorm.ne']

theorem integrableOn_euclideanPressureHeatKernel {x : V} (hx : x ≠ 0) :
    IntegrableOn (fun t => euclideanPressureHeatKernel t x) (Ioi (0 : ℝ)) := by
  by_contra hn
  have h := integral_euclideanPressureHeatKernel_eq_newtonPotential hx
  rw [integral_undef hn] at h
  exact (inv_ne_zero (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hx))) h.symm

theorem norm_euclideanWaveVector_sq (k : WaveVector) : ‖euclideanWaveVector k‖ ^ 2 = waveLengthSq k := by
  rw [EuclideanSpace.norm_sq_eq, waveLengthSq]
  simp [euclideanWaveVector, Real.norm_eq_abs, sq_abs]

private theorem frequencyUnit_sq_heat : frequencyUnit ^ 2 = -((4 * Real.pi ^ 2 : ℝ) : ℂ) := by
  unfold frequencyUnit
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

/-- The double divergence of a stress, followed by one more derivative, at a torus mode. -/
noncomputable def periodicPressureHeatSourceMode (S : Fin 3 → Fin 3 → WaveVector → ℂ)
    (i : Fin 3) (k : WaveVector) : ℂ :=
  (frequencyUnit * (k i : ℂ)) * ∑ j : Fin 3, ∑ l : Fin 3,
    (frequencyUnit * (k j : ℂ)) * (frequencyUnit * (k l : ℂ)) * S j l k

private theorem periodicPressureHeatSourceMode_eq (S : Fin 3 → Fin 3 → WaveVector → ℂ)
    (i : Fin 3) (k : WaveVector) :
    periodicPressureHeatSourceMode S i k =
      ((4 * Real.pi ^ 2 * waveLengthSq k : ℝ) : ℂ) *
        ((frequencyUnit * (k i : ℂ)) * periodicStressPressureMode S k) := by
  by_cases hk : k = 0
  · subst k
    simp [periodicPressureHeatSourceMode]
  have hq : (waveLengthSq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (waveLengthSq_pos hk).ne'
  have hdouble : (∑ j : Fin 3, ∑ l : Fin 3,
      (frequencyUnit * (k j : ℂ)) * (frequencyUnit * (k l : ℂ)) * S j l k) =
      frequencyUnit ^ 2 * ∑ j : Fin 3, ∑ l : Fin 3, (k j : ℂ) * (k l : ℂ) * S j l k := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [periodicPressureHeatSourceMode, hdouble, frequencyUnit_sq_heat, periodicStressPressureMode]
  push_cast
  field_simp [hq]

/-- Integrating the heat-regularized stress source from `ε` to infinity gives the
    pressure-gradient mode regularized at time `ε`. -/
theorem integral_heatSourceMode_eq_regularizedPressureGradient (S : Fin 3 → Fin 3 → WaveVector → ℂ)
    (i : Fin 3) (k : WaveVector) (ε : ℝ) :
    (∫ t in Ioi ε, Complex.exp (-((4 * Real.pi ^ 2 * waveLengthSq k * t : ℝ) : ℂ)) *
      periodicPressureHeatSourceMode S i k) =
      Complex.exp (-((4 * Real.pi ^ 2 * waveLengthSq k * ε : ℝ) : ℂ)) *
        ((frequencyUnit * (k i : ℂ)) * periodicStressPressureMode S k) := by
  by_cases hk : k = 0
  · subst k
    simp [periodicPressureHeatSourceMode]
  let a : ℝ := 4 * Real.pi ^ 2 * waveLengthSq k
  have ha : 0 < a := mul_pos (by positivity) (waveLengthSq_pos hk)
  have hn : (-(a : ℂ)).re < 0 := by simp only [Complex.neg_re, Complex.ofReal_re]; linarith
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hcast (s : ℝ) : -((a * s : ℝ) : ℂ) = -(a : ℂ) * (s : ℂ) := by push_cast; ring
  change (∫ t in Ioi ε, Complex.exp (-((a * t : ℝ) : ℂ)) * periodicPressureHeatSourceMode S i k) =
    Complex.exp (-((a * ε : ℝ) : ℂ)) * ((frequencyUnit * (k i : ℂ)) * periodicStressPressureMode S k)
  simp only [hcast]
  have hInt := integral_exp_mul_complex_Ioi hn ε
  calc
    _ = (∫ t in Ioi ε, Complex.exp (-(a : ℂ) * t)) * periodicPressureHeatSourceMode S i k := integral_mul_const _ _
    _ = _ := by
      rw [hInt, periodicPressureHeatSourceMode_eq, show (↑(4 * Real.pi ^ 2 * waveLengthSq k : ℝ) : ℂ) = ↑a from rfl]
      field_simp [haC]

/-- For a regular periodic slice, the Euclidean heat convolution of the pressure gradient
    agrees mode by mode with the integrated heat evolution of the stress source. -/
theorem SolvesOn.periodicFourierCoeff_heatRegularizedPressureGradient_eq_integral {T τ ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hτ : τ ∈ Ico 0 T) {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (k : WaveVector) :
    let g (x : Space) : ℂ := (spatialGradient (fun y => p (y, τ)) x i : ℂ)
    let S := periodicVelocityStressCoeff (fun x => u (x, τ))
    periodicFourierCoeff (euclideanConvolutionOfPeriodic (ContinuousLinearMap.id ℝ V)
      (fun y => (euclideanPressureHeatKernel ε y : ℂ)) g) k =
      ∫ t in Ioi ε, Complex.exp (-((4 * Real.pi ^ 2 * waveLengthSq k * t : ℝ) : ℂ)) *
        periodicPressureHeatSourceMode S i k := by
  intro g S
  have hp := smooth_space_slice hu.pressureSmooth hτ
  have hg : Continuous g := Complex.ofRealCLM.continuous.comp (smooth_coordinateDerivative hp i).continuous
  have hgper (x : Space) (j : Fin 3) : g (x + basis j) = g x := by
    exact congrArg Complex.ofReal (periodic_fderiv_basis (hp.differentiable (by simp))
      (fun y l => hu.pressurePeriodic (y, τ) ((mem_before (y, τ) T).mpr hτ) l) i x j)
  rw [periodicFourierCoeff_euclideanPressureHeatKernel _ hε hg hgper,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, norm_euclideanWaveVector_sq,
    hu.periodicFourierCoeff_pressureGradient_eq_stress hν hτ i k, integral_heatSourceMode_eq_regularizedPressureGradient]
  congr 3
  push_cast
  ring

end NavierStokes
