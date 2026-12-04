import FourierModes
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# The spectral Galerkin evolution

The finite truncation is a polynomial real vector field on complex
Fourier amplitudes. The nonlinear coefficient uses the conservative
form of the nonlinearity before applying the modewise Leray projection.
-/

open Set
open scoped ContDiff ComplexConjugate

namespace NavierStokes

abbrev ModeState (S : Finset WaveVector) := {k // k ∈ S} → ComplexVelocity

noncomputable def modeValue (S : Finset WaveVector) (a : ModeState S) (k : WaveVector) : ComplexVelocity :=
  if hk : k ∈ S then a ⟨k, hk⟩ else 0

@[simp] theorem modeValue_of_mem {S : Finset WaveVector} (a : ModeState S) {k : WaveVector}
    (hk : k ∈ S) : modeValue S a k = a ⟨k, hk⟩ := by simp [modeValue, hk]

@[simp] theorem modeValue_of_notMem {S : Finset WaveVector} (a : ModeState S) {k : WaveVector}
    (hk : k ∉ S) : modeValue S a k = 0 := by simp [modeValue, hk]

noncomputable def convectiveCoefficient (S : Finset WaveVector) (a b : ModeState S)
    (k : WaveVector) : ComplexVelocity :=
  frequencyUnit • ∑ l ∈ S, waveDot k (modeValue S a l) • modeValue S b (k - l)

@[simp] theorem convectiveCoefficient_zero_mode (S : Finset WaveVector) (a b : ModeState S) :
    convectiveCoefficient S a b 0 = 0 := by simp [convectiveCoefficient]

noncomputable def viscousRate (ν : ℝ) (k : WaveVector) : ℝ :=
  ν * ((2 * Real.pi) ^ 2 * waveLengthSq k)

theorem viscousRate_nonneg {ν : ℝ} (hν : 0 ≤ ν) (k : WaveVector) : 0 ≤ viscousRate ν k :=
  mul_nonneg hν (mul_nonneg (sq_nonneg _) (waveLengthSq_nonneg k))

@[simp] theorem viscousRate_neg_mode (ν : ℝ) (k : WaveVector) : viscousRate ν (-k) = viscousRate ν k := by
  simp [viscousRate]

noncomputable def galerkinRhs (ν : ℝ) (S : Finset WaveVector) (a : ModeState S) : ModeState S :=
  fun k => -lerayMode k (convectiveCoefficient S a a k) - (viscousRate ν k : ℂ) • a k

@[simp] theorem waveDot_galerkinRhs (ν : ℝ) (S : Finset WaveVector) (a : ModeState S)
    (k : {m // m ∈ S}) :
    waveDot k (galerkinRhs ν S a k) = -(viscousRate ν k : ℂ) * waveDot k (a k) := by
  simp only [galerkinRhs, waveDot_sub_value, waveDot_neg_value, waveDot_lerayMode,
    neg_zero, zero_sub, waveDot_smul, neg_mul]

noncomputable def waveDotCLM (k : WaveVector) : ComplexVelocity →L[ℝ] ℂ :=
  ∑ i : Fin 3, (k i : ℂ) • ContinuousLinearMap.proj i

theorem waveDotCLM_apply (k : WaveVector) (a : ComplexVelocity) : waveDotCLM k a = waveDot k a := by
  simp [waveDotCLM, waveDot, ContinuousLinearMap.sum_apply, smul_eq_mul]

theorem smooth_modeValue {S : Finset WaveVector} (k : WaveVector) :
    ContDiff ℝ ∞ (fun a : ModeState S => modeValue S a k) := by
  classical
  by_cases hk : k ∈ S
  · let k' : {i // i ∈ S} := ⟨k, hk⟩
    simpa only [modeValue_of_mem _ hk] using (contDiff_apply ℝ ComplexVelocity (n := ∞) k')
  · simp only [modeValue_of_notMem _ hk]
    exact contDiff_const

theorem smooth_waveDot (k : WaveVector) : ContDiff ℝ ∞ (waveDot k) := by
  simpa only [waveDotCLM_apply] using (waveDotCLM k).contDiff (n := ∞)

private theorem smooth_complex_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {g : E → ComplexVelocity} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x • g x) := by
  apply contDiff_pi.mpr
  intro i
  exact hf.mul ((contDiff_apply ℝ ℂ i).comp hg)

theorem smooth_lerayMode (k : WaveVector) : ContDiff ℝ ∞ (lerayMode k) := by
  have hc : ContDiff ℝ ∞ (fun a : ComplexVelocity => waveDot k a / (waveLengthSq k : ℂ)) := by
    simp only [div_eq_mul_inv]
    exact (smooth_waveDot k).mul contDiff_const
  exact contDiff_id.sub (smooth_complex_smul hc contDiff_const)

theorem smooth_convectiveCoefficient_diag (S : Finset WaveVector) (k : WaveVector) :
    ContDiff ℝ ∞ (fun a => convectiveCoefficient S a a k) := by
  unfold convectiveCoefficient
  apply smooth_complex_smul contDiff_const
  exact ContDiff.sum fun l _ => smooth_complex_smul ((smooth_waveDot k).comp (smooth_modeValue l))
    (smooth_modeValue (k - l))

theorem smooth_galerkinRhs (ν : ℝ) (S : Finset WaveVector) : ContDiff ℝ ∞ (galerkinRhs ν S) := by
  apply contDiff_pi.mpr
  intro k
  exact ((smooth_lerayMode k).comp (smooth_convectiveCoefficient_diag S k)).neg.sub
    (smooth_complex_smul contDiff_const (contDiff_apply ℝ ComplexVelocity k))

theorem smooth_autonomous_ode_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : ContDiff ℝ ∞ f) {S : Set ℝ} (hS : IsOpen S) {a : ℝ → E}
    (ha : ∀ t ∈ S, HasDerivAt a (f (a t)) t) : ContDiffOn ℝ ∞ a S := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (fun t ht => (ha t ht).continuousAt.continuousWithinAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hS]
    refine ⟨fun t ht => (ha t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)
    exact ((hf.of_le hn).comp_contDiffOn ih).congr
      (fun t ht => (ha t ht).deriv)

/-- Each finite spectral truncation has a smooth local solution on an open
    interval about its initial time. -/
theorem exists_galerkin_local (ν : ℝ) (S : Finset WaveVector) (a₀ : ModeState S) :
    ∃ ε > (0 : ℝ), ∃ a : ℝ → ModeState S, a 0 = a₀ ∧
      ContDiffOn ℝ ∞ a (Ioo (-ε) ε) ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt a (galerkinRhs ν S (a t)) t := by
  have hs := smooth_galerkinRhs ν S
  have hs' : ContDiffAt ℝ 1 (galerkinRhs ν S) a₀ := (hs.of_le (by simp)).contDiffAt
  obtain ⟨a, h₀, ε, hε, hd⟩ := hs'.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hder : ∀ t ∈ Ioo (-ε) ε, HasDerivAt a (galerkinRhs ν S (a t)) t := by simpa using hd
  exact ⟨ε, hε, a, h₀, smooth_autonomous_ode_on hs isOpen_Ioo hder, hder⟩

end NavierStokes
