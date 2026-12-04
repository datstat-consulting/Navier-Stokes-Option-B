import FourierMoments
import PeriodicIntegration
import PeriodicTorus

/-!
# Fourier decay of smooth periodic fields

Integration by parts moves a spatial derivative to the character, producing
the exact Fourier multiplier. Iterating in a coordinate of maximal frequency
gives summability with every polynomial weight.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

section ComplexBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_periodicFourierCoeff_le {f : Space → E} (hp : ∀ x j, f (x + basis j) = f x)
    (k : WaveVector) : ‖periodicFourierCoeff f k‖ ≤ ∫ x in unitCell, ‖f x‖ := by
  rw [periodicFourierCoeff_eq_unitCell hp]
  simpa only [norm_smul, norm_modeCharacter, one_mul] using
    norm_integral_le_integral_norm (μ := volume.restrict unitCell) (fun x => modeCharacter (-k) x • f x)

end ComplexBanach

theorem periodicFourierCoeff_fderiv_basis {f : Space → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : ∀ x j, f (x + basis j) = f x) (i : Fin 3) (k : WaveVector) :
    periodicFourierCoeff (fun x => fderiv ℝ f x (basis i)) k =
      (frequencyUnit * (k i : ℂ)) * periodicFourierCoeff f k := by
  let χ := modeCharacter (-k)
  let d x := fderiv ℝ f x (basis i)
  let σ := frequencyUnit * (k i : ℂ)
  have hc : ContDiff ℝ 1 χ := (smooth_modeCharacter (-k)).of_le (by simp)
  have hpχ (x : Space) (j : Fin 3) : χ (x + basis j) = χ x := modeCharacter_periodic (-k) x j
  have hpd := periodic_fderiv_basis (hf.differentiable (by decide)) hp i
  have hg : ContDiff ℝ 1 (fun x => χ x * f x) := hc.mul hf
  have hgp (x : Space) (j : Fin 3) : χ (x + basis j) * f (x + basis j) = χ x * f x := by
    rw [hpχ x j, hp x j]
  have hzero := cellIntegral_fderiv_basis_zero hg hgp i 0
  have he (x : Space) : fderiv ℝ (fun y => χ y * f y) x (basis i) = χ x * d x - σ * (χ x * f x) := by
    letI : ContinuousSMul ℝ ℂ := by
      constructor
      change Continuous (fun y : ℝ × ℂ => (y.1 : ℂ) * y.2)
      exact (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
    have h₁ : HasFDerivAt χ (fderiv ℝ χ x) x := (hc.differentiable (by decide) x).hasFDerivAt
    have h₂ : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiable (by decide) x).hasFDerivAt
    have hd := (HasFDerivAt.mul (𝕜 := ℝ) h₁ h₂).fderiv
    change fderiv ℝ (fun y => χ y * f y) x = _ at hd
    rw [hd]
    change χ x * d x + f x * fderiv ℝ (modeCharacter (-k)) x (basis i) = _
    simp only [χ, σ, modeCharacter_fderiv, Pi.neg_apply, Int.cast_neg]
    ring
  have hcontd : Continuous d := (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hint₁ : IntegrableOn (fun x => χ x * d x) unitCell :=
    (hc.continuous.mul hcontd).continuousOn.integrableOn_compact isCompact_Icc
  have hint₂ : IntegrableOn (fun x => σ * (χ x * f x)) unitCell :=
    (continuous_const.mul hg.continuous).continuousOn.integrableOn_compact isCompact_Icc
  have heq : (∫ x in unitCell, χ x * d x - σ * (χ x * f x)) = 0 := by
    rw [← funext he]
    simpa only [periodicCell, zero_add, unitCell] using hzero
  let L : ℂ →L[ℝ] ℂ := σ • ContinuousLinearMap.id ℝ ℂ
  have hint : IntegrableOn (fun x => χ x * f x) unitCell :=
    hg.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hmul := L.integral_comp_comm hint
  change (∫ x in unitCell, σ * (χ x * f x)) = σ * ∫ x in unitCell, χ x * f x at hmul
  rw [integral_sub hint₁ hint₂, hmul] at heq
  change periodicFourierCoeff d k = σ * periodicFourierCoeff f k
  simpa only [periodicFourierCoeff_eq_unitCell (f := d) hpd, periodicFourierCoeff_eq_unitCell hp, smul_eq_mul]
    using sub_eq_zero.mp heq

noncomputable def iteratedCoordinateDerivative (i : Fin 3) : ℕ → (Space → ℂ) → Space → ℂ
  | 0, f => f
  | n + 1, f => fun x => fderiv ℝ (iteratedCoordinateDerivative i n f) x (basis i)

theorem smooth_periodic_iteratedCoordinateDerivative {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x j, f (x + basis j) = f x) (i : Fin 3) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedCoordinateDerivative i n f) ∧
      ∀ x j, iteratedCoordinateDerivative i n f (x + basis j) = iteratedCoordinateDerivative i n f x := by
  induction n with
  | zero => exact ⟨hf, hp⟩
  | succ n ih =>
    exact ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const,
      periodic_fderiv_basis (ih.1.differentiable (by simp)) ih.2 i⟩

theorem periodicFourierCoeff_iteratedCoordinateDerivative {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x j, f (x + basis j) = f x) (i : Fin 3) (k : WaveVector) (n : ℕ) :
    periodicFourierCoeff (iteratedCoordinateDerivative i n f) k =
      (frequencyUnit * (k i : ℂ)) ^ n * periodicFourierCoeff f k := by
  induction n with
  | zero => simp [iteratedCoordinateDerivative]
  | succ n ih =>
    obtain ⟨hs, hper⟩ := smooth_periodic_iteratedCoordinateDerivative hf hp i n
    rw [iteratedCoordinateDerivative, periodicFourierCoeff_fderiv_basis (hs.of_le (by simp)) hper,
      ih, ← mul_assoc, pow_succ']

/-- The polynomial coefficient estimate uses integrals of the indicated spatial derivatives. -/
theorem periodicFourierCoeff_weight_le {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x j, f (x + basis j) = f x) (p : ℕ) (k : WaveVector) :
    waveWeight p k * ‖periodicFourierCoeff f k‖ ≤ (4 : ℝ) ^ p *
      ((∫ x in unitCell, ‖f x‖) +
        (∑ i : Fin 3, ∫ x in unitCell, ‖iteratedCoordinateDerivative i p f x‖) / (2 * Real.pi) ^ p) := by
  let b (i : Fin 3) := ∫ x in unitCell, ‖iteratedCoordinateDerivative i p f x‖
  let B := ∑ i : Fin 3, b i
  let A := ∫ x in unitCell, ‖f x‖
  let d := (2 * Real.pi) ^ p
  have hd : 0 < d := by dsimp [d]; positivity
  have hb (i : Fin 3) : 0 ≤ b i := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |(k j : ℝ)|) Finset.univ_nonempty
  let m := |(k i : ℝ)|
  have hm : 0 ≤ m := abs_nonneg _
  have hsum : waveSize k ≤ 3 * m := by
    calc
      _ ≤ ∑ _j : Fin 3, m := Finset.sum_le_sum fun j hj => hi j hj
      _ = _ := by simp [nsmul_eq_mul]
  have hsize : 1 + waveSize k ≤ 4 * max 1 m := by linarith [le_max_left (1 : ℝ) m, le_max_right (1 : ℝ) m]
  have hmax : (max 1 m) ^ p ≤ 1 + m ^ p := by
    rcases le_total m 1 with h | h
    · rw [max_eq_left h, one_pow]
      exact le_add_of_nonneg_right (pow_nonneg hm p)
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
  have hweight : waveWeight p k ≤ (4 : ℝ) ^ p * (1 + m ^ p) := by
    calc
      _ ≤ (4 * max 1 m) ^ p := pow_le_pow_left₀ (add_nonneg zero_le_one (waveSize_nonneg k)) hsize p
      _ = (4 : ℝ) ^ p * (max 1 m) ^ p := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hD : d * (m ^ p * ‖periodicFourierCoeff f k‖) ≤ B := by
    have hcoeff := norm_periodicFourierCoeff_le (smooth_periodic_iteratedCoordinateDerivative hf hp i p).2 k
    rw [periodicFourierCoeff_iteratedCoordinateDerivative hf hp, norm_mul, norm_pow, norm_mul,
      norm_frequencyUnit, Complex.norm_intCast, mul_pow, mul_assoc] at hcoeff
    exact hcoeff.trans (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i))
  have hiCoeff : m ^ p * ‖periodicFourierCoeff f k‖ ≤ B / d := by
    rw [le_div_iff₀ hd, mul_comm]
    exact hD
  calc
    _ ≤ ((4 : ℝ) ^ p * (1 + m ^ p)) * ‖periodicFourierCoeff f k‖ :=
      mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ = (4 : ℝ) ^ p * (‖periodicFourierCoeff f k‖ + m ^ p * ‖periodicFourierCoeff f k‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (norm_periodicFourierCoeff_le hp k) hiCoeff) (by positivity)

/-- Smooth periodic fields have Fourier coefficients that decay faster than any inverse
polynomial weight. The bound is uniform over all frequencies. -/
theorem periodicFourierCoeff_weight_bound {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x j, f (x + basis j) = f x) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k, waveWeight p k * ‖periodicFourierCoeff f k‖ ≤ C := by
  have hA : 0 ≤ ∫ x in unitCell, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ ∑ i : Fin 3, ∫ x in unitCell, ‖iteratedCoordinateDerivative i p f x‖ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  exact ⟨_, by positivity, periodicFourierCoeff_weight_le hf hp p⟩

theorem summable_weighted_periodicFourierCoeff {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x j, f (x + basis j) = f x) (p : ℕ) :
    Summable (fun k => waveWeight p k * ‖periodicFourierCoeff f k‖) := by
  obtain ⟨C, _, hC⟩ := periodicFourierCoeff_weight_bound hf hp (p + 6)
  refine (summable_inv_waveWeight_six.mul_left C).of_nonneg_of_le
    (fun k => mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _)) (fun k => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (waveWeight_pos 6 k)]
  calc
    _ = waveWeight (p + 6) k * ‖periodicFourierCoeff f k‖ := by rw [waveWeight_add_exponent]; ring
    _ ≤ _ := hC k

end NavierStokes
