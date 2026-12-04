import OptionB
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fourier modes on the unit three-torus

The normalization here is for period one, so the symbol of a spatial
derivative is `2π i kⱼ` and the Laplacian has symbol `-(2π)² |k|²`.
-/

open scoped ContDiff ComplexConjugate

namespace NavierStokes

abbrev WaveVector := Fin 3 → ℤ
abbrev ComplexVelocity := Fin 3 → ℂ

noncomputable def frequencyUnit : ℂ := 2 * (Real.pi : ℂ) * Complex.I

noncomputable def waveLengthSq (k : WaveVector) : ℝ := ∑ i, (k i : ℝ) ^ 2

theorem waveLengthSq_nonneg (k : WaveVector) : 0 ≤ waveLengthSq k :=
  Finset.sum_nonneg fun i _ => sq_nonneg (k i : ℝ)

theorem waveLengthSq_pos {k : WaveVector} (hk : k ≠ 0) : 0 < waveLengthSq k := by
  apply lt_of_le_of_ne (waveLengthSq_nonneg k)
  intro hz
  apply hk
  funext i
  have hi : (k i : ℝ) ^ 2 ≤ waveLengthSq k :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  rw [← hz] at hi
  have hz' : (k i : ℝ) = 0 := eq_zero_of_pow_eq_zero (le_antisymm hi (sq_nonneg _))
  exact_mod_cast hz'

@[simp] theorem waveLengthSq_zero : waveLengthSq 0 = 0 := by simp [waveLengthSq]

@[simp] theorem waveLengthSq_neg (k : WaveVector) : waveLengthSq (-k) = waveLengthSq k := by
  simp [waveLengthSq]

noncomputable def complexWave (k : WaveVector) : ComplexVelocity := fun i => (k i : ℂ)

noncomputable def waveDot (k : WaveVector) (a : ComplexVelocity) : ℂ :=
  ∑ i, (k i : ℂ) * a i

@[simp] theorem waveDot_zero_mode (a : ComplexVelocity) : waveDot 0 a = 0 := by simp [waveDot]

@[simp] theorem waveDot_zero_value (k : WaveVector) : waveDot k 0 = 0 := by simp [waveDot]

@[simp] theorem waveDot_add_value (k : WaveVector) (a b : ComplexVelocity) :
    waveDot k (a + b) = waveDot k a + waveDot k b := by
  simp [waveDot, mul_add, Finset.sum_add_distrib]

@[simp] theorem waveDot_sub_value (k : WaveVector) (a b : ComplexVelocity) :
    waveDot k (a - b) = waveDot k a - waveDot k b := by
  simp [waveDot, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem waveDot_neg_value (k : WaveVector) (a : ComplexVelocity) :
    waveDot k (-a) = -waveDot k a := by simp [waveDot, Finset.sum_neg_distrib]

@[simp] theorem waveDot_smul (k : WaveVector) (c : ℂ) (a : ComplexVelocity) :
    waveDot k (c • a) = c * waveDot k a := by
  simp only [waveDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem waveDot_add_mode (k l : WaveVector) (a : ComplexVelocity) :
    waveDot (k + l) a = waveDot k a + waveDot l a := by
  simp [waveDot, add_mul, Finset.sum_add_distrib]

@[simp] theorem waveDot_neg_mode (k : WaveVector) (a : ComplexVelocity) :
    waveDot (-k) a = -waveDot k a := by simp [waveDot, Finset.sum_neg_distrib]

@[simp] theorem waveDot_complexWave (k : WaveVector) :
    waveDot k (complexWave k) = (waveLengthSq k : ℂ) := by
  simp [waveDot, complexWave, waveLengthSq, pow_two]

noncomputable def conjugateVelocity (a : ComplexVelocity) : ComplexVelocity :=
  fun i => conj (a i)

@[simp] theorem conjugateVelocity_zero : conjugateVelocity 0 = 0 := by ext i; simp [conjugateVelocity]

@[simp] theorem conjugateVelocity_smul (c : ℂ) (a : ComplexVelocity) :
    conjugateVelocity (c • a) = conj c • conjugateVelocity a := by ext i; simp [conjugateVelocity]

@[simp] theorem conjugateVelocity_sub (a b : ComplexVelocity) :
    conjugateVelocity (a - b) = conjugateVelocity a - conjugateVelocity b := by
  ext i; simp [conjugateVelocity]

@[simp] theorem conjugateVelocity_neg (a : ComplexVelocity) :
    conjugateVelocity (-a) = -conjugateVelocity a := by ext i; simp [conjugateVelocity]

theorem conjugateVelocity_sum {ι : Type*} (s : Finset ι) (a : ι → ComplexVelocity) :
    conjugateVelocity (∑ i ∈ s, a i) = ∑ i ∈ s, conjugateVelocity (a i) := by
  ext j
  simp [conjugateVelocity, Finset.sum_apply, map_sum]

@[simp] theorem conjugateVelocity_complexWave (k : WaveVector) :
    conjugateVelocity (complexWave k) = complexWave k := by ext i; simp [conjugateVelocity, complexWave]

@[simp] theorem waveDot_conjugateVelocity (k : WaveVector) (a : ComplexVelocity) :
    waveDot k (conjugateVelocity a) = conj (waveDot k a) := by
  simp [waveDot, conjugateVelocity]

noncomputable def lerayMode (k : WaveVector) (a : ComplexVelocity) : ComplexVelocity :=
  a - (waveDot k a / (waveLengthSq k : ℂ)) • complexWave k

@[simp] theorem waveDot_lerayMode (k : WaveVector) (a : ComplexVelocity) :
    waveDot k (lerayMode k a) = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hsq : (waveLengthSq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (waveLengthSq_pos hk).ne'
  simp [lerayMode, div_mul_cancel₀ _ hsq]

theorem lerayMode_of_solenoidal {k : WaveVector} {a : ComplexVelocity} (ha : waveDot k a = 0) :
    lerayMode k a = a := by simp [lerayMode, ha]

@[simp] theorem lerayMode_zero (k : WaveVector) : lerayMode k 0 = 0 := by simp [lerayMode]

@[simp] theorem lerayMode_idem (k : WaveVector) (a : ComplexVelocity) :
    lerayMode k (lerayMode k a) = lerayMode k a := lerayMode_of_solenoidal (waveDot_lerayMode k a)

@[simp] theorem lerayMode_neg_mode (k : WaveVector) (a : ComplexVelocity) :
    lerayMode (-k) a = lerayMode k a := by
  have hn : complexWave (-k) = -complexWave k := by ext i; simp [complexWave]
  simp [lerayMode, hn, neg_div]

@[simp] theorem lerayMode_conjugate (k : WaveVector) (a : ComplexVelocity) :
    lerayMode k (conjugateVelocity a) = conjugateVelocity (lerayMode k a) := by
  simp [lerayMode]

noncomputable def modePhase (k : WaveVector) : Space →L[ℝ] ℂ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i).smulRight (frequencyUnit * (k i : ℂ))

theorem modePhase_apply (k : WaveVector) (x : Space) :
    modePhase k x = ∑ i, (x i : ℂ) * (frequencyUnit * (k i : ℂ)) := by
  simp only [modePhase, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  exact Finset.sum_congr rfl fun i _ => Complex.real_smul (x := x i)

theorem modePhase_basis (k : WaveVector) (i : Fin 3) :
    modePhase k (basis i) = frequencyUnit * (k i : ℂ) := by
  classical
  rw [modePhase_apply]
  rw [Finset.sum_eq_single i]
  · simp [basis]
  · intro j _ hji
    simp [basis, Pi.single_eq_of_ne hji]
  · simp

noncomputable def modeCharacter (k : WaveVector) (x : Space) : ℂ := Complex.exp (modePhase k x)

theorem modeCharacter_eq_mFourier (k : WaveVector) (x : Space) :
    modeCharacter k x = UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) := by
  rw [modeCharacter, modePhase_apply, Complex.exp_sum]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_one, div_one]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  unfold frequencyUnit
  ring

theorem modeCharacter_add (k l : WaveVector) (x : Space) :
    modeCharacter (k + l) x = modeCharacter k x * modeCharacter l x := by
  simp only [modeCharacter_eq_mFourier, UnitAddTorus.mFourier_add]

theorem modeCharacter_periodic (k : WaveVector) (x : Space) (i : Fin 3) :
    modeCharacter k (x + basis i) = modeCharacter k x := by
  rw [modeCharacter, map_add, Complex.exp_add, modePhase_basis]
  have he : Complex.exp (frequencyUnit * (k i : ℂ)) = 1 := by
    simpa only [frequencyUnit, mul_comm] using Complex.exp_int_mul_two_pi_mul_I (k i)
  rw [he, mul_one]
  rfl

theorem smooth_modeCharacter (k : WaveVector) : ContDiff ℝ ∞ (modeCharacter k) :=
  (Complex.contDiff_exp (𝕜 := ℝ)).comp (modePhase k).contDiff

theorem modeCharacter_fderiv (k : WaveVector) (x : Space) (i : Fin 3) :
    fderiv ℝ (modeCharacter k) x (basis i) =
      (frequencyUnit * (k i : ℂ)) * modeCharacter k x := by
  have hd := (((Complex.hasStrictFDerivAt_exp_real (modePhase k x)).hasFDerivAt).comp x
    (modePhase k).hasFDerivAt).fderiv
  change fderiv ℝ (modeCharacter k) x = _ at hd
  rw [hd]
  simp [modeCharacter, modePhase_basis, smul_eq_mul, mul_comm]

@[simp] theorem norm_modeCharacter (k : WaveVector) (x : Space) : ‖modeCharacter k x‖ = 1 := by
  rw [modeCharacter, Complex.norm_exp, modePhase_apply, Complex.re_sum]
  simp [frequencyUnit, Complex.mul_re, Complex.mul_im]

end NavierStokes
