import PeriodicFrameKernelBounds
import FourierLattice
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Normalized Gaussian windows on the periodic torus

At spatial scale `R⁻¹` the unnormalized Fourier coefficient is
`exp (-(2π |n| / R)² / 2)`. The lattice normalization provides both the
unit-norm window needed by the tight frame and the scale factor in the
kernel estimate.
-/

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

noncomputable def periodicGaussianProfile (R : ℝ) (n : WaveVector) : ℝ :=
  Real.exp (-((frequencyMagnitude n / R) ^ 2) / 2)

private theorem periodicGaussianProfile_pos (R : ℝ) (n : WaveVector) :
    0 < periodicGaussianProfile R n := Real.exp_pos _

private theorem periodicGaussianProfile_le_one (R : ℝ) (n : WaveVector) :
    periodicGaussianProfile R n ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

private theorem exp_neg_sq_half_mul_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    Real.exp (-(x ^ 2) / 2) * (1 + x) ^ N ≤ (N.factorial : ℝ) * Real.exp 2 := by
  have hN : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have ht := (div_le_iff₀ hN).mp (Real.pow_div_factorial_le_exp (1 + x) (by positivity) N)
  calc
    _ ≤ Real.exp (-(x ^ 2) / 2) * (Real.exp (1 + x) * (N.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
    _ = (N.factorial : ℝ) * (Real.exp (-(x ^ 2) / 2) * Real.exp (1 + x)) := by ring
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 1)])) hN.le

/-- The continuous Gaussian has the same polynomial tail majorant used
    in the lattice coefficient bounds. -/
theorem exp_neg_sq_half_le_div_one_add_pow {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    Real.exp (-(x ^ 2) / 2) ≤ (N.factorial : ℝ) * Real.exp 2 / (1 + x) ^ N :=
  (le_div_iff₀ (pow_pos (by positivity) N)).mpr (exp_neg_sq_half_mul_pow_le hx N)

private noncomputable def realGaussianProfile (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

private noncomputable def gaussianDerivativePolynomial : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => (gaussianDerivativePolynomial m).derivative - Polynomial.X * gaussianDerivativePolynomial m

private theorem hasDerivAt_gaussianPolynomial (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t => P.eval t * realGaussianProfile t)
      ((P.derivative - Polynomial.X * P).eval x * realGaussianProfile x) x := by
  have hG : HasDerivAt realGaussianProfile (-x * realGaussianProfile x) x := by
    convert (((hasDerivAt_id x).pow 2).neg.div_const 2).exp using 1
    simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one,
      realGaussianProfile]
    ring
  convert (P.hasDerivAt x).mul hG using 1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  ring

private theorem iteratedDeriv_realGaussianProfile (m : ℕ) :
    iteratedDeriv m realGaussianProfile = fun x => (gaussianDerivativePolynomial m).eval x * realGaussianProfile x := by
  induction m with
  | zero => simp [iteratedDeriv_zero, gaussianDerivativePolynomial]
  | succ m hm =>
    rw [iteratedDeriv_succ, hm]
    funext x
    exact (hasDerivAt_gaussianPolynomial (gaussianDerivativePolynomial m) x).deriv

private theorem hasDerivAt_iteratedDeriv_realGaussianProfile (m : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv m realGaussianProfile) (iteratedDeriv (m + 1) realGaussianProfile x) x := by
  rw [iteratedDeriv_realGaussianProfile m, iteratedDeriv_realGaussianProfile (m + 1)]
  exact hasDerivAt_gaussianPolynomial (gaussianDerivativePolynomial m) x

private theorem exists_iteratedDeriv_realGaussianProfile_le (m N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ, |iteratedDeriv m realGaussianProfile x| ≤ C / (1 + |x|) ^ N := by
  let P := gaussianDerivativePolynomial m
  let C := ∑ j ∈ P.support, |P.coeff j| * (((j + N).factorial : ℝ) * Real.exp 2)
  refine ⟨C, Finset.sum_nonneg fun j _ => by positivity, fun x => ?_⟩
  have hbase : 0 < 1 + |x| := by positivity
  have hG : 0 < realGaussianProfile x := Real.exp_pos _
  rw [iteratedDeriv_realGaussianProfile, le_div_iff₀ (pow_pos hbase N)]
  change |P.eval x * realGaussianProfile x| * (1 + |x|) ^ N ≤ C
  rw [abs_mul, abs_of_pos hG, Polynomial.eval_eq_sum, Polynomial.sum_def, mul_assoc]
  calc
    _ ≤ (∑ j ∈ P.support, |P.coeff j * x ^ j|) * (realGaussianProfile x * (1 + |x|) ^ N) := by
      exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ j ∈ P.support, |P.coeff j| * (|x| ^ j * (realGaussianProfile x * (1 + |x|) ^ N)) := by
      simp only [Finset.sum_mul, abs_mul, abs_pow, mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ (1 + |x|) ^ j * (realGaussianProfile x * (1 + |x|) ^ N) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _)
            (by positivity)
        _ = Real.exp (-((|x|) ^ 2) / 2) * (1 + |x|) ^ (j + N) := by
          rw [realGaussianProfile, sq_abs, pow_add]
          ring
        _ ≤ _ := exp_neg_sq_half_mul_pow_le (abs_nonneg x) (j + N)

/-- The directional derivatives of the scalar Gaussian have polynomial
    decay at every prescribed order. -/
theorem exists_abs_iteratedDeriv_exp_neg_sq_half_le (m N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ,
      |iteratedDeriv m (fun y : ℝ => Real.exp (-y ^ 2 / 2)) x| ≤ C / (1 + |x|) ^ N :=
  exists_iteratedDeriv_realGaussianProfile_le m N

private theorem hasDerivAt_iterate_fwdDiff (F : ℕ → ℝ → ℝ)
    (hF : ∀ j x, HasDerivAt (F j) (F (j + 1) x) x) (h : ℝ) (m j : ℕ) (x : ℝ) :
    HasDerivAt ((fwdDiff h)^[m] (F j)) (((fwdDiff h)^[m] (F (j + 1))) x) x := by
  induction m generalizing x with
  | zero => exact hF j x
  | succ m ih =>
    simpa only [Function.iterate_succ_apply', fwdDiff, Function.comp_apply, id_eq, mul_one] using
      (((ih (x + h)).comp x ((hasDerivAt_id x).add_const h)).sub (ih x))

/-- A finite difference of order `m` is bounded by `h^m` times a derivative
    bound on the interval covered by all of its shifted arguments. -/
theorem norm_iterate_fwdDiff_le_of_derivative_chain (F : ℕ → ℝ → ℝ)
    (hF : ∀ j x, HasDerivAt (F j) (F (j + 1) x) x) {h B : ℝ} (hh : 0 ≤ h)
    (m j : ℕ) (x : ℝ) (hbound : ∀ t ∈ Icc x (x + (m : ℝ) * h), ‖F (j + m) t‖ ≤ B) :
    ‖((fwdDiff h)^[m] (F j)) x‖ ≤ h ^ m * B := by
  induction m generalizing j x with
  | zero => simpa using hbound x (by simp)
  | succ m ih =>
    let I := Icc x (x + h)
    have hx : x ≤ x + h := le_add_of_nonneg_right hh
    have hderiv : ∀ y ∈ I, HasDerivWithinAt ((fwdDiff h)^[m] (F j))
        (((fwdDiff h)^[m] (F (j + 1))) y) I y :=
      fun y _ => (hasDerivAt_iterate_fwdDiff F hF h m j y).hasDerivWithinAt
    have hderiv_bound (y : ℝ) (hy : y ∈ I) : ‖((fwdDiff h)^[m] (F (j + 1))) y‖ ≤ h ^ m * B := by
      apply ih
      intro z hz
      rw [show j + 1 + m = j + (m + 1) by omega]
      apply hbound
      refine ⟨hy.1.trans hz.1, ?_⟩
      calc
        _ ≤ y + (m : ℝ) * h := hz.2
        _ ≤ x + h + (m : ℝ) * h := add_le_add hy.2 le_rfl
        _ = _ := by push_cast; ring
    rw [Function.iterate_succ_apply']
    change ‖((fwdDiff h)^[m] (F j)) (x + h) - ((fwdDiff h)^[m] (F j)) x‖ ≤ _
    calc
      _ ≤ (h ^ m * B) * ‖x + h - x‖ := (convex_Icc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hderiv_bound (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
      _ = _ := by rw [show x + h - x = h by ring, Real.norm_of_nonneg hh, pow_succ]; ring

theorem periodicGaussianProfile_le_inv_pow {R : ℝ} (hR : 0 < R) (N : ℕ) (n : WaveVector) :
    periodicGaussianProfile R n ≤ (N.factorial : ℝ) * Real.exp 2 / (1 + frequencyMagnitude n / R) ^ N := by
  have hx := div_nonneg (frequencyMagnitude_nonneg n) hR.le
  exact (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + frequencyMagnitude n / R) N)).mpr
    (exp_neg_sq_half_mul_pow_le hx N)

theorem summable_periodicGaussianProfile {R : ℝ} (hR : 0 < R) : Summable (periodicGaussianProfile R) := by
  let A := 1 + 3 * R / (2 * Real.pi)
  have hA : 0 < A := by dsimp only [A]; positivity
  refine (summable_inv_waveWeight_six.mul_left (A ^ 6 * ((6 : ℕ).factorial : ℝ) * Real.exp 2)).of_nonneg_of_le
    (fun n => (periodicGaussianProfile_pos R n).le) fun n => ?_
  have hx : 0 ≤ frequencyMagnitude n / R := div_nonneg (frequencyMagnitude_nonneg n) hR.le
  have hw : waveSize n ≤ 3 * Real.sqrt (waveLengthSq n) := by
    simp only [waveSize, Fin.sum_univ_three]
    linarith only [wave_coordinate_le n 0, wave_coordinate_le n 1, wave_coordinate_le n 2]
  have he : 3 * R / (2 * Real.pi) * (frequencyMagnitude n / R) = 3 * Real.sqrt (waveLengthSq n) := by
    unfold frequencyMagnitude
    field_simp [hR.ne', Real.pi_ne_zero]
  have hbase : 1 + waveSize n ≤ A * (1 + frequencyMagnitude n / R) := by
    dsimp only [A]
    nlinarith only [hw, hx, he, show 0 ≤ 3 * R / (2 * Real.pi) by positivity]
  rw [← div_eq_mul_inv, le_div_iff₀ (waveWeight_pos 6 n)]
  calc
    _ ≤ periodicGaussianProfile R n * (A * (1 + frequencyMagnitude n / R)) ^ 6 := by
      apply mul_le_mul_of_nonneg_left _ (periodicGaussianProfile_pos R n).le
      exact pow_le_pow_left₀ (by linarith [waveSize_nonneg n]) hbase _
    _ = A ^ 6 * (periodicGaussianProfile R n * (1 + frequencyMagnitude n / R) ^ 6) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (exp_neg_sq_half_mul_pow_le hx 6) (pow_nonneg hA.le 6)

private theorem summable_sq_periodicGaussianProfile {R : ℝ} (hR : 0 < R) :
    Summable (fun n => periodicGaussianProfile R n ^ 2) := by
  refine (summable_periodicGaussianProfile hR).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
  rw [pow_two]
  exact mul_le_of_le_one_right (periodicGaussianProfile_pos R n).le (periodicGaussianProfile_le_one R n)

noncomputable def periodicGaussianNormalization (R : ℝ) : ℝ :=
  Real.sqrt (∑' n, periodicGaussianProfile R n ^ 2)

private noncomputable def gaussianCubeFloor : ℝ := Real.exp (-(3 * (2 * Real.pi) ^ 2) / 2)

private theorem gaussianCubeFloor_pos : 0 < gaussianCubeFloor := Real.exp_pos _

private theorem gaussianCubeFloor_le_periodicGaussianProfile {R : ℝ} (hR : 0 < R)
    {n : WaveVector} (hn : n ∈ waveBox ⌊R⌋₊) : gaussianCubeFloor ≤ periodicGaussianProfile R n := by
  have hi (i : Fin 3) : |(n i : ℝ)| ≤ R := ((mem_waveBox.mp hn) i).trans (Nat.floor_le hR.le)
  have hsq : waveLengthSq n ≤ 3 * R ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, R ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
      _ = _ := by simp
  have hfreq : (frequencyMagnitude n / R) ^ 2 ≤ 3 * (2 * Real.pi) ^ 2 := by
    rw [frequencyMagnitude, div_pow, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg n),
      div_le_iff₀ (sq_pos_of_pos hR)]
    calc
      _ ≤ (2 * Real.pi) ^ 2 * (3 * R ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by ring
  exact Real.exp_le_exp.mpr (by linarith only [hfreq])

private theorem periodicGaussianProfile_mass_lower {R : ℝ} (hR : 0 < R) :
    gaussianCubeFloor ^ 2 * R ^ 3 ≤ ∑' n, periodicGaussianProfile R n ^ 2 := by
  let S := waveBox ⌊R⌋₊
  have hf : 0 ≤ (⌊R⌋₊ : ℝ) := Nat.cast_nonneg _
  have hRbox : R ≤ 2 * (⌊R⌋₊ : ℝ) + 1 := by linarith [Nat.lt_floor_add_one R]
  have hcard : R ^ 3 ≤ (S.card : ℝ) := by
    change R ^ 3 ≤ ((waveBox ⌊R⌋₊).card : ℝ)
    simp only [waveBox_card_eq, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact pow_le_pow_left₀ hR.le hRbox 3
  calc
    _ ≤ (S.card : ℝ) * gaussianCubeFloor ^ 2 := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcard (sq_nonneg gaussianCubeFloor)
    _ = ∑ _n ∈ S, gaussianCubeFloor ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, periodicGaussianProfile R n ^ 2 := Finset.sum_le_sum fun _ hn =>
      pow_le_pow_left₀ gaussianCubeFloor_pos.le (gaussianCubeFloor_le_periodicGaussianProfile hR hn) 2
    _ ≤ _ := (summable_sq_periodicGaussianProfile hR).sum_le_tsum _ fun _ _ => sq_nonneg _

private theorem periodicGaussianNormalization_lower {R : ℝ} (hR : 0 < R) :
    gaussianCubeFloor * (R * Real.sqrt R) ≤ periodicGaussianNormalization R := by
  have hs : (gaussianCubeFloor * (R * Real.sqrt R)) ^ 2 = gaussianCubeFloor ^ 2 * R ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hR.le]
    ring
  calc
    _ = Real.sqrt (gaussianCubeFloor ^ 2 * R ^ 3) := by
      rw [← hs, Real.sqrt_sq (mul_nonneg gaussianCubeFloor_pos.le (mul_nonneg hR.le (Real.sqrt_nonneg R)))]
    _ ≤ _ := Real.sqrt_le_sqrt (periodicGaussianProfile_mass_lower hR)

private theorem periodicGaussianNormalization_pos {R : ℝ} (hR : 0 < R) :
    0 < periodicGaussianNormalization R :=
  (mul_pos gaussianCubeFloor_pos (mul_pos hR (Real.sqrt_pos.mpr hR))).trans_le (periodicGaussianNormalization_lower hR)

noncomputable def periodicGaussianCoeff (R : ℝ) (n : WaveVector) : ℂ :=
  ((periodicGaussianProfile R n / periodicGaussianNormalization R : ℝ) : ℂ)

/-- The Gaussian window synthesized by its normalized periodic Fourier series. -/
noncomputable def periodicGaussianWindow (R : ℝ) : C(PacketTorus, ℂ) :=
  ∑' n, periodicGaussianCoeff R n • UnitAddTorus.mFourier n

private theorem norm_periodicGaussianCoeff {R : ℝ} (hR : 0 < R) (n : WaveVector) :
    ‖periodicGaussianCoeff R n‖ = periodicGaussianProfile R n / periodicGaussianNormalization R := by
  rw [periodicGaussianCoeff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (periodicGaussianProfile_pos R n).le (periodicGaussianNormalization_pos hR).le)]

theorem mFourierCoeff_periodicGaussianWindow {R : ℝ} (hR : 0 < R) (n : WaveVector) :
    UnitAddTorus.mFourierCoeff (periodicGaussianWindow R) n = periodicGaussianCoeff R n := by
  apply mFourierCoeff_tsum_periodicModes _ n
  simpa only [norm_periodicGaussianCoeff hR, div_eq_mul_inv] using
    (summable_periodicGaussianProfile hR).mul_right ((periodicGaussianNormalization R)⁻¹)

/-- Exact unit normalization for the periodic frame. -/
theorem lintegral_sq_periodicGaussianWindow {R : ℝ} (hR : 0 < R) :
    (∫⁻ x : PacketTorus, ‖periodicGaussianWindow R x‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1 := by
  rw [lintegral_sq_periodicContinuous_eq_modes]
  simp only [mFourierCoeff_periodicGaussianWindow hR, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) _]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ?_]
  · simp only [norm_periodicGaussianCoeff hR, div_pow, tsum_div_const]
    have hmass : 0 < ∑' n, periodicGaussianProfile R n ^ 2 :=
      (mul_pos (sq_pos_of_pos gaussianCubeFloor_pos) (pow_pos hR 3)).trans_le (periodicGaussianProfile_mass_lower hR)
    rw [periodicGaussianNormalization, Real.sq_sqrt hmass.le, div_self hmass.ne', ENNReal.ofReal_one]
  · simpa only [norm_periodicGaussianCoeff hR, div_eq_mul_inv, mul_pow, inv_pow] using
      (summable_sq_periodicGaussianProfile hR).mul_right ((periodicGaussianNormalization R ^ 2)⁻¹)

noncomputable def periodicGaussianDecayConstant (N : ℕ) : ℝ :=
  (N.factorial : ℝ) * Real.exp 2 / gaussianCubeFloor

theorem periodicGaussianDecayConstant_pos (N : ℕ) : 0 < periodicGaussianDecayConstant N := by
  have hN : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  exact div_pos (mul_pos hN (Real.exp_pos _)) gaussianCubeFloor_pos

/-- Scale-uniform window decay with the factor `R⁻³ᐟ²` from lattice
    normalization. The constant depends only on the decay order. -/
theorem norm_mFourierCoeff_periodicGaussianWindow_le {R : ℝ} (hR : 0 < R) (N : ℕ) (n : WaveVector) :
    ‖UnitAddTorus.mFourierCoeff (periodicGaussianWindow R) n‖ ≤
      (periodicGaussianDecayConstant N / (R * Real.sqrt R)) / (1 + frequencyMagnitude n / R) ^ N := by
  rw [mFourierCoeff_periodicGaussianWindow hR, norm_periodicGaussianCoeff hR]
  have hR' := mul_pos hR (Real.sqrt_pos.mpr hR)
  have hc := mul_pos gaussianCubeFloor_pos hR'
  calc
    _ ≤ periodicGaussianProfile R n / (gaussianCubeFloor * (R * Real.sqrt R)) :=
      div_le_div_of_nonneg_left (periodicGaussianProfile_pos R n).le hc (periodicGaussianNormalization_lower hR)
    _ ≤ ((N.factorial : ℝ) * Real.exp 2 / (1 + frequencyMagnitude n / R) ^ N) /
          (gaussianCubeFloor * (R * Real.sqrt R)) :=
      div_le_div_of_nonneg_right (periodicGaussianProfile_le_inv_pow hR N n) hc.le
    _ = _ := by
      unfold periodicGaussianDecayConstant
      field_simp [hc.ne', hR'.ne', gaussianCubeFloor_pos.ne', show 0 < 1 + frequencyMagnitude n / R by
        have hn := div_nonneg (frequencyMagnitude_nonneg n) hR.le
        positivity]

/-- Frequency separation bound for two Gaussian frame slices at comparable
    scales. The growth of the band intersection cancels the two window
    normalization factors. -/
theorem norm_periodicGaussianPacketKernel_le (S T : Finset WaveVector) (p q : WaveVector → ℝ)
    (z w : PacketTorus × WaveVector) (N : ℕ) {R r K B : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hK : 0 < K) (hcomp : R ≤ K * r) (hB : 0 ≤ B)
    (hp : ∀ n ∈ S, |p n| ≤ 1) (hq : ∀ n ∈ T, |q n| ≤ 1)
    (hcard : ((S ∩ T).card : ℝ) ≤ B * R ^ 3) :
    ‖periodicPacketKernel (periodicGaussianWindow R) (periodicGaussianWindow r) S T p q z w‖ ≤
      (B * periodicGaussianDecayConstant N ^ 2 * (K * Real.sqrt K)) /
        (1 + frequencyMagnitude (z.2 - w.2) / R) ^ N := by
  have hR := hr.trans_le hrR
  let a := R * Real.sqrt R
  let b := r * Real.sqrt r
  let C := periodicGaussianDecayConstant N
  have ha : 0 < a := mul_pos hR (Real.sqrt_pos.mpr hR)
  have hb : 0 < b := mul_pos hr (Real.sqrt_pos.mpr hr)
  have hC : 0 < C := periodicGaussianDecayConstant_pos N
  have ha2 : a ^ 2 = R ^ 3 := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt hR.le]
    ring
  have hscale : a / b ≤ K * Real.sqrt K := by
    apply (div_le_iff₀ hb).mpr
    have hroot : Real.sqrt R ≤ Real.sqrt K * Real.sqrt r := by
      simpa only [Real.sqrt_mul hK.le] using Real.sqrt_le_sqrt hcomp
    calc
      _ ≤ (K * r) * (Real.sqrt K * Real.sqrt r) :=
        mul_le_mul hcomp hroot (Real.sqrt_nonneg R) (mul_nonneg hK.le hr.le)
      _ = _ := by dsimp only [b]; ring
  refine norm_periodicPacketKernel_le_of_window_decay _ _ S T p q z w N hR
    (div_nonneg hC.le ha.le) (div_nonneg hC.le hb.le) hp hq
    (norm_mFourierCoeff_periodicGaussianWindow_le hR N) ?_ ?_
  · intro n
    have hn := frequencyMagnitude_nonneg n
    have hden : 1 + frequencyMagnitude n / R ≤ 1 + frequencyMagnitude n / r :=
      add_le_add le_rfl (div_le_div_of_nonneg_left hn hr hrR)
    have hd : 0 < 1 + frequencyMagnitude n / R := by
      have := div_nonneg hn hR.le
      positivity
    exact (norm_mFourierCoeff_periodicGaussianWindow_le hr N n).trans
      (div_le_div_of_nonneg_left (div_nonneg hC.le hb.le) (pow_pos hd N) (pow_le_pow_left₀ hd.le hden N))
  · calc
      _ ≤ (B * R ^ 3) * ((C / a) * (C / b)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (B * C ^ 2) * (a / b) := by rw [← ha2]; field_simp [ha.ne', hb.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (mul_nonneg hB (sq_nonneg C))

private theorem abs_exp_sub_le_max (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ max (Real.exp a) (Real.exp b) * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · simpa only [abs_sub_comm, max_comm] using this b a (le_of_not_ge hab)
  have he := Real.exp_le_exp.mpr hab
  rw [max_eq_left he, abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonneg (sub_nonneg.mpr hab)]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b - a)) (Real.exp_nonneg a)
  rw [← Real.exp_add, sub_add_cancel] at hh
  nlinarith only [hh]

private theorem norm_periodicGaussianCoeff_sub_le {R : ℝ} (hR : 0 < R) (n m : WaveVector) :
    ‖periodicGaussianCoeff R n - periodicGaussianCoeff R m‖ ≤
      max (‖periodicGaussianCoeff R n‖) (‖periodicGaussianCoeff R m‖) *
        |(-((frequencyMagnitude n / R) ^ 2) / 2) - (-((frequencyMagnitude m / R) ^ 2) / 2)| := by
  let Z := periodicGaussianNormalization R
  let a := -((frequencyMagnitude n / R) ^ 2) / 2
  let b := -((frequencyMagnitude m / R) ^ 2) / 2
  have hZ : 0 < Z := periodicGaussianNormalization_pos hR
  rw [norm_periodicGaussianCoeff hR, norm_periodicGaussianCoeff hR]
  change ‖((Real.exp a / Z : ℝ) : ℂ) - ((Real.exp b / Z : ℝ) : ℂ)‖ ≤
    max (Real.exp a / Z) (Real.exp b / Z) * |a - b|
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hZ]
  have hmax : max (Real.exp a / Z) (Real.exp b / Z) = max (Real.exp a) (Real.exp b) / Z := by
    rcases le_total (Real.exp a) (Real.exp b) with hab | hba
    · rw [max_eq_right hab, max_eq_right (div_le_div_of_nonneg_right hab hZ.le)]
    · rw [max_eq_left hba, max_eq_left (div_le_div_of_nonneg_right hba hZ.le)]
  calc
    _ ≤ (max (Real.exp a) (Real.exp b) * |a - b|) / Z :=
      div_le_div_of_nonneg_right (abs_exp_sub_le_max a b) hZ.le
    _ = _ := by rw [hmax]; ring

/-- A bounded lattice shift gives an additional `R⁻¹` in the difference of
    normalized Gaussian Fourier coefficients. The polynomial decay order is
    arbitrary. -/
theorem norm_mFourierCoeff_periodicGaussianWindow_forwardDiff_le {R : ℝ} (hR : 1 ≤ R)
    (N : ℕ) (n d : WaveVector) :
    let D := frequencyMagnitude d
    ‖UnitAddTorus.mFourierCoeff (periodicGaussianWindow R) (n + d) -
      UnitAddTorus.mFourierCoeff (periodicGaussianWindow R) n‖ ≤
      (periodicGaussianDecayConstant (N + 1) / (R * Real.sqrt R)) * (1 + D) ^ (N + 1) *
        (D / R * (2 + D) / 2) / (1 + frequencyMagnitude n / R) ^ N := by
  intro D
  have hRp := zero_lt_one.trans_le hR
  let x := frequencyMagnitude n / R
  let y := frequencyMagnitude (n + d) / R
  let M := 1 + D
  let C := periodicGaussianDecayConstant (N + 1) / (R * Real.sqrt R)
  let J := D / R * (2 + D) / 2
  have hD : 0 ≤ D := frequencyMagnitude_nonneg d
  have hx : 0 ≤ x := div_nonneg (frequencyMagnitude_nonneg n) hRp.le
  have hy : 0 ≤ y := div_nonneg (frequencyMagnitude_nonneg (n + d)) hRp.le
  have hM : 1 ≤ M := le_add_of_nonneg_right hD
  have hMp := zero_lt_one.trans_le hM
  have hC : 0 ≤ C := div_nonneg (periodicGaussianDecayConstant_pos _).le (mul_nonneg hRp.le (Real.sqrt_nonneg _))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hxp : 0 < 1 + x := by positivity
  have hyp : 0 < 1 + y := by positivity
  have hfirst : y ≤ x + D / R := by
    simpa only [add_div] using div_le_div_of_nonneg_right (frequencyMagnitude_add_le n d) hRp.le
  have hsecond : x ≤ y + D / R := by
    have h := frequencyMagnitude_add_le (n + d) (-d)
    rw [show n + d + -d = n by abel, frequencyMagnitude_neg] at h
    simpa only [add_div] using div_le_div_of_nonneg_right h hRp.le
  have hdiff : |y - x| ≤ D / R := abs_le.mpr ⟨by linarith only [hsecond], by linarith only [hfirst]⟩
  have hstep : D / R ≤ D := (div_le_iff₀ hRp).mpr (le_mul_of_one_le_right hD hR)
  have hsum : x + y ≤ (2 + D) * (1 + x) := by nlinarith only [hfirst, hstep, hx, mul_nonneg hD hx]
  have hdiff_sq : |(-(y ^ 2) / 2) - (-(x ^ 2) / 2)| ≤ J * (1 + x) := by
    rw [show (-(y ^ 2) / 2) - (-(x ^ 2) / 2) = (y - x) * (-(x + y)) / 2 by ring,
      abs_div, abs_mul, abs_neg, abs_of_nonneg (add_nonneg hx hy), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (D / R * ((2 + D) * (1 + x))) / 2 := div_le_div_of_nonneg_right
        (mul_le_mul hdiff hsum (add_nonneg hx hy) (div_nonneg hD hRp.le)) (by norm_num)
      _ = _ := by dsimp only [J]; ring
  have hwidth : (1 + x) / M ≤ 1 + y := by
    apply (div_le_iff₀ hMp).mpr
    dsimp only [M]
    nlinarith only [hstep, hsecond, mul_nonneg hD hy]
  have hxdec : ‖periodicGaussianCoeff R n‖ ≤ C * M ^ (N + 1) / (1 + x) ^ (N + 1) := by
    rw [← mFourierCoeff_periodicGaussianWindow hRp]
    exact (norm_mFourierCoeff_periodicGaussianWindow_le hRp (N + 1) n).trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right hC (one_le_pow₀ hM)) (pow_nonneg hxp.le _))
  have hydec : ‖periodicGaussianCoeff R (n + d)‖ ≤ C * M ^ (N + 1) / (1 + x) ^ (N + 1) := by
    rw [← mFourierCoeff_periodicGaussianWindow hRp]
    calc
      _ ≤ C / (1 + y) ^ (N + 1) := norm_mFourierCoeff_periodicGaussianWindow_le hRp (N + 1) (n + d)
      _ ≤ C / ((1 + x) / M) ^ (N + 1) := by
        have hpos := div_pos hxp hMp
        exact div_le_div_of_nonneg_left hC (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hwidth _)
      _ = _ := by rw [div_pow, div_div_eq_mul_div]
  simp only [mFourierCoeff_periodicGaussianWindow hRp]
  calc
    _ ≤ max (‖periodicGaussianCoeff R (n + d)‖) (‖periodicGaussianCoeff R n‖) *
        |(-(y ^ 2) / 2) - (-(x ^ 2) / 2)| := norm_periodicGaussianCoeff_sub_le hRp _ _
    _ ≤ (C * M ^ (N + 1) / (1 + x) ^ (N + 1)) * (J * (1 + x)) :=
      mul_le_mul (max_le hydec hxdec) hdiff_sq (abs_nonneg _) (by positivity)
    _ = C * M ^ (N + 1) * J / (1 + x) ^ N := by
      rw [pow_succ (1 + x) N]
      field_simp [hxp.ne']

/-- Coordinate differences of any order preserve arbitrary polynomial
    decay for the normalized window, with one inverse scale per difference. -/
theorem norm_mFourierCoeff_periodicGaussianWindow_iterate_axis_fwdDiff_le (m N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → ∀ (i : Fin 3) (n : WaveVector),
      ‖((fwdDiff (Pi.single i (1 : ℤ)))^[m])
        (fun a => UnitAddTorus.mFourierCoeff (periodicGaussianWindow R) a) n‖ ≤
        (C / ((R * Real.sqrt R) * R ^ m)) / (1 + frequencyMagnitude n / R) ^ N := by
  obtain ⟨C₀, hC₀, hderiv⟩ := exists_iteratedDeriv_realGaussianProfile_le m N
  let T := 1 + (m : ℝ) * (2 * Real.pi)
  let U := C₀ * ((N.factorial : ℝ) * Real.exp 2) * T ^ N
  have hT : 0 < T := by dsimp only [T]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  refine ⟨(2 * Real.pi) ^ m * U / gaussianCubeFloor,
    div_nonneg (mul_nonneg (by positivity) hU) gaussianCubeFloor_pos.le, ?_⟩
  intro R hR i n
  have hRp := zero_lt_one.trans_le hR
  let s := 2 * Real.pi / R
  let u (a : WaveVector) := s * (a i : ℝ)
  let qSq (a : WaveVector) := ∑ j ∈ Finset.univ.erase i, (s * (a j : ℝ)) ^ 2
  let E (a : WaveVector) := Real.exp (-(qSq a) / 2)
  let e : WaveVector := Pi.single i 1
  let Z := periodicGaussianNormalization R
  have hs : 0 < s := by dsimp only [s]; positivity
  have hZ : 0 < Z := periodicGaussianNormalization_pos hRp
  have hE (a : WaveVector) : 0 < E a := Real.exp_pos _
  have hqSq (a : WaveVector) : 0 ≤ qSq a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsplit (a : WaveVector) : (frequencyMagnitude a / R) ^ 2 = qSq a + u a ^ 2 := by
    calc
      _ = ∑ j : Fin 3, (s * (a j : ℝ)) ^ 2 := by
        rw [frequencyMagnitude, div_pow, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg _), waveLengthSq]
        simp only [s, mul_pow, div_pow, ← Finset.mul_sum]
        ring
      _ = _ := (Finset.sum_erase_add Finset.univ (fun j : Fin 3 => (s * (a j : ℝ)) ^ 2)
        (Finset.mem_univ i)).symm
  have hprofile (a : WaveVector) : periodicGaussianProfile R a = E a * realGaussianProfile (u a) := by
    rw [periodicGaussianProfile, hsplit, realGaussianProfile]
    change Real.exp (-(qSq a + u a ^ 2) / 2) = Real.exp (-(qSq a) / 2) * Real.exp (-(u a ^ 2) / 2)
    rw [← Real.exp_add]
    congr 1
    ring
  have hshift (a : WaveVector) : u (a + e) = u a + s := by
    simp [u, e, Pi.add_apply, Int.cast_add, mul_add]
  have hsame (a : WaveVector) : E (a + e) = E a := by
    apply congrArg (fun t : ℝ => Real.exp (-t / 2))
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.add_apply, e, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]
  have hpull (l : ℕ) (a : WaveVector) : ((fwdDiff e)^[l] (periodicGaussianCoeff R)) a =
      ((E a / Z * ((fwdDiff s)^[l] realGaussianProfile) (u a) : ℝ) : ℂ) := by
    induction l generalizing a with
    | zero =>
      change ((periodicGaussianProfile R a / Z : ℝ) : ℂ) = _
      rw [hprofile]
      congr 1
      change E a * realGaussianProfile (u a) / Z = E a / Z * realGaussianProfile (u a)
      ring
    | succ l hl =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change ((fwdDiff e)^[l] (periodicGaussianCoeff R)) (a + e) -
        ((fwdDiff e)^[l] (periodicGaussianCoeff R)) a =
        ((E a / Z * (((fwdDiff s)^[l] realGaussianProfile) (u a + s) -
          ((fwdDiff s)^[l] realGaussianProfile) (u a)) : ℝ) : ℂ)
      rw [hl, hl, hsame, hshift, ← Complex.ofReal_sub, mul_sub]
  let Q := Real.sqrt (qSq n)
  let A := 1 + frequencyMagnitude n / R
  have hfreq : 0 ≤ frequencyMagnitude n / R := div_nonneg (frequencyMagnitude_nonneg n) hRp.le
  have hA : 0 < A := by dsimp only [A]; positivity
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hQ2 : Q ^ 2 = qSq n := Real.sq_sqrt (hqSq n)
  have hEuclid : frequencyMagnitude n / R ≤ |u n| + Q := by
    have hsq : (frequencyMagnitude n / R) ^ 2 ≤ (|u n| + Q) ^ 2 := by
      nlinarith only [hsplit n, hQ2, sq_abs (u n), mul_nonneg (abs_nonneg (u n)) hQ]
    simpa only [Real.sqrt_sq hfreq, Real.sqrt_sq (add_nonneg (abs_nonneg (u n)) hQ)] using Real.sqrt_le_sqrt hsq
  have hwidth (t : ℝ) (ht : t ∈ Icc (u n) (u n + (m : ℝ) * s)) :
      A ≤ T * (1 + |t|) * (1 + Q) := by
    have htstep : |t - u n| ≤ (m : ℝ) * s := abs_le.mpr ⟨by linarith [ht.1, mul_nonneg (Nat.cast_nonneg m) hs.le],
      by linarith [ht.2]⟩
    have ht' : |u n| ≤ |t| + (m : ℝ) * (2 * Real.pi) := calc
      _ = |t + (u n - t)| := by rw [show t + (u n - t) = u n by ring]
      _ ≤ |t| + |u n - t| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl (by
        rw [abs_sub_comm (u n) t]
        exact htstep.trans (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hR) (Nat.cast_nonneg _)))
    calc
      _ ≤ (1 + |u n|) * (1 + Q) := by
        dsimp only [A]
        nlinarith only [hEuclid, mul_nonneg (abs_nonneg (u n)) hQ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        dsimp only [T]
        nlinarith only [ht', mul_nonneg (show 0 ≤ (m : ℝ) * (2 * Real.pi) by positivity) (abs_nonneg t)])
        (by positivity)
  have hEdec : E n * (1 + Q) ^ N ≤ (N.factorial : ℝ) * Real.exp 2 := by
    simpa only [hQ2, E] using exp_neg_sq_half_mul_pow_le hQ N
  have hweight : 0 < A ^ N * E n := mul_pos (pow_pos hA _) (hE n)
  have hdbound (t : ℝ) (ht : t ∈ Icc (u n) (u n + (m : ℝ) * s)) :
      ‖iteratedDeriv m realGaussianProfile t‖ ≤ U / (A ^ N * E n) := by
    have hd := (le_div_iff₀ (pow_pos (show 0 < 1 + |t| by positivity) N)).mp (hderiv t)
    rw [Real.norm_eq_abs, le_div_iff₀ hweight]
    calc
      _ ≤ |iteratedDeriv m realGaussianProfile t| * ((T * (1 + |t|) * (1 + Q)) ^ N * E n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le (hwidth t ht) _) (hE n).le) (abs_nonneg _)
      _ = (|iteratedDeriv m realGaussianProfile t| * (1 + |t|) ^ N) * (E n * (1 + Q) ^ N) * T ^ N := by
        rw [mul_pow, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hd hEdec (mul_nonneg (hE n).le (by positivity)) hC₀) (pow_nonneg hT.le _)
  have hreal : ‖((fwdDiff s)^[m] realGaussianProfile) (u n)‖ ≤ s ^ m * (U / (A ^ N * E n)) := by
    simpa only [zero_add, iteratedDeriv_zero] using
      norm_iterate_fwdDiff_le_of_derivative_chain (fun j => iteratedDeriv j realGaussianProfile)
        hasDerivAt_iteratedDeriv_realGaussianProfile hs.le m 0 (u n) (by simpa only [zero_add] using hdbound)
  have hc : (fun a => UnitAddTorus.mFourierCoeff (periodicGaussianWindow R) a) = periodicGaussianCoeff R :=
    funext (mFourierCoeff_periodicGaussianWindow hRp)
  change ‖((fwdDiff e)^[m]) (fun a => UnitAddTorus.mFourierCoeff (periodicGaussianWindow R) a) n‖ ≤ _
  rw [hc, hpull, Complex.norm_real, norm_mul, Real.norm_eq_abs (E n / Z),
    abs_of_nonneg (div_nonneg (hE n).le hZ.le)]
  have hlow := periodicGaussianNormalization_lower hRp
  have hscale := mul_pos hRp (Real.sqrt_pos.mpr hRp)
  calc
    _ ≤ E n / Z * (s ^ m * (U / (A ^ N * E n))) := mul_le_mul_of_nonneg_left hreal (div_nonneg (hE n).le hZ.le)
    _ = s ^ m * U / (Z * A ^ N) := by field_simp [hZ.ne', hA.ne', (hE n).ne']
    _ ≤ s ^ m * U / ((gaussianCubeFloor * (R * Real.sqrt R)) * A ^ N) :=
      div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hs.le _) hU)
        (mul_pos (mul_pos gaussianCubeFloor_pos hscale) (pow_pos hA _))
        (mul_le_mul_of_nonneg_right hlow (pow_nonneg hA.le _))
    _ = _ := by
      change s ^ m * U / ((gaussianCubeFloor * (R * Real.sqrt R)) * A ^ N) =
        ((2 * Real.pi) ^ m * U / gaussianCubeFloor) / ((R * Real.sqrt R) * R ^ m) / A ^ N
      dsimp only [s]
      rw [div_pow]
      field_simp [hRp.ne', (Real.sqrt_pos.mpr hRp).ne', gaussianCubeFloor_pos.ne', hA.ne']

end NavierStokes
