import AffineFourierDissipation
import AffineSobolevEnergyTest

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The order-one Bessel weight controls the Fourier frequency. -/
theorem norm_le_annularSobolevWeight {s : ℝ} (hs : 1 ≤ s) (ξ : V) :
    ‖ξ‖ ≤ annularSobolevWeight s ξ := by
  have hsq : annularSobolevWeight 1 ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    unfold annularSobolevWeight
    rw [show (1 : ℝ) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (by positivity)]
  have h₁ : ‖ξ‖ ≤ annularSobolevWeight 1 ξ := by
    apply (sq_le_sq₀ (norm_nonneg ξ) (annularSobolevWeight_pos 1 ξ).le).mp
    rw [hsq]
    linarith
  exact h₁.trans (annularSobolevWeight_mono hs ξ)

/-- The Fourier gradient is square-integrable when the test has a Bessel
    coordinate of order at least one, with a root-independent bound. -/
theorem RepresentsFourierSobolev.radialGradient_bound {s : ℝ} (hs : 1 ≤ s)
    {u z : L² F} (hz : RepresentsFourierSobolev s u z) :
    MemLp (radialFourierGradient u) 2 volume ∧
      (∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2) ≤ (2 * Real.pi) ^ 2 * ‖z‖ ^ 2 := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hmeas : AEStronglyMeasurable (radialFourierGradient u) volume := by
    unfold radialFourierGradient
    exact ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_norm))).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable (𝓕 u))
  have hpoint : ∀ᵐ ξ ∂volume, ‖radialFourierGradient u ξ‖ ≤ c * ‖z ξ‖ := by
    filter_upwards [hz] with ξ hξ
    rw [hξ, radialFourierGradient, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_smul,
      Real.norm_of_nonneg (annularSobolevWeight_pos s ξ).le]
    have h := mul_le_mul_of_nonneg_right (norm_le_annularSobolevWeight hs ξ) (norm_nonneg ((𝓕 u) ξ))
    have h' := mul_le_mul_of_nonneg_left h hc
    dsimp only [c]
    nlinarith
  have hgrad : MemLp (radialFourierGradient u) 2 volume := by
    refine ((Lp.memLp z).const_smul c).mono hmeas ?_
    filter_upwards [hpoint] with ξ hξ
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc] using hξ
  refine ⟨hgrad, ?_⟩
  have hI := (memLp_two_iff_integrable_sq_norm hmeas).mp hgrad
  have hZ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
  calc
    _ ≤ ∫ ξ, c ^ 2 * ‖z ξ‖ ^ 2 := integral_mono_ae hI (hZ.const_mul _) (by
      filter_upwards [hpoint] with ξ hξ
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hξ 2)
    _ = _ := by rw [integral_const_mul, integral_sq_norm_lp_eq]

/-- A nonnegative-order Bessel coordinate controls the underlying L² field. -/
theorem RepresentsFourierSobolev.norm_sq_le {s : ℝ} (hs : 0 ≤ s)
    {u z : L² F} (hz : RepresentsFourierSobolev s u z) : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  let U : L² F := 𝓕 u
  have hpoint : ∀ᵐ ξ ∂volume, ‖U ξ‖ ^ 2 ≤ ‖z ξ‖ ^ 2 := by
    filter_upwards [hz] with ξ hξ
    have hw : 1 ≤ annularSobolevWeight s ξ := by
      simpa only [annularSobolevWeight_zero] using annularSobolevWeight_mono hs ξ
    rw [hξ, norm_smul, Real.norm_of_nonneg (annularSobolevWeight_pos s ξ).le]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hw) 2
  have hI (v : L² F) : Integrable (fun ξ => ‖v ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have h := integral_mono_ae (hI U) (hI z) hpoint
  simpa only [integral_sq_norm_lp_eq, U, Lp.norm_fourier_eq] using h

end NavierStokes
