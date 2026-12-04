import GalerkinEvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating factor for the Galerkin modes

The Duhamel identity treats viscosity exactly at each mode. It is the
starting point for estimates that can hold uniformly over the truncation.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

noncomputable def projectedConvection (S : Finset WaveVector) (a b : ModeState S) (k : WaveVector) :
    ComplexVelocity := lerayMode k (convectiveCoefficient S a b k)

noncomputable def heatFactor (ν t : ℝ) (k : WaveVector) : ℝ :=
  Real.exp (-viscousRate ν k * t)

theorem continuous_projectedConvection_diag (S : Finset WaveVector) (k : WaveVector) :
    Continuous (fun a => projectedConvection S a a k) :=
  (smooth_lerayMode k).continuous.comp (smooth_convectiveCoefficient_diag S k).continuous

theorem continuous_heatFactor (ν : ℝ) (k : WaveVector) : Continuous (fun t => heatFactor ν t k) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private theorem mode_deriv {ν : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S} {t : ℝ}
    (ha : HasDerivAt a (galerkinRhs ν S (a t)) t) (k : {m // m ∈ S}) :
    HasDerivAt (fun s => a s k)
      (-projectedConvection S (a t) (a t) k - viscousRate ν k • a t k) t := by
  have h := (ContinuousLinearMap.proj k : ModeState S →L[ℝ] ComplexVelocity).hasFDerivAt.comp_hasDerivAt t ha
  change HasDerivAt (fun s => a s k) (galerkinRhs ν S (a t) k) t at h
  have heq : (viscousRate ν k : ℂ) • a t k = viscousRate ν k • a t k := by
    funext i
    exact Complex.real_smul.symm
  simpa only [galerkinRhs, projectedConvection, heq] using h

private theorem mode_heat_deriv {ν t s : ℝ} (k : WaveVector) :
    HasDerivAt (fun r => heatFactor ν (t - r) k) (viscousRate ν k * heatFactor ν (t - s) k) s := by
  simpa [heatFactor, mul_comm] using
    ((((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-viscousRate ν k)).exp)

theorem continuousOn_heat_weighted {ν t : ℝ} {J : Set ℝ} {v : ℝ → ComplexVelocity}
    (k : WaveVector) (hv : ContinuousOn v J) :
    ContinuousOn (fun s => heatFactor ν (t - s) k • v s) J := by
  apply continuousOn_pi.mpr
  intro i
  change ContinuousOn (fun s => heatFactor ν (t - s) k • v s i) J
  simp_rw [Complex.real_smul]
  exact (Complex.continuous_ofReal.comp
    ((continuous_heatFactor ν k).comp (continuous_const.sub continuous_id))).continuousOn.mul
      ((continuous_apply i).comp_continuousOn hv)

/-- Exact modewise Duhamel formula for a finite Galerkin solution. -/
theorem galerkin_mode_duhamel {ν t : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (h₀ : 0 ≤ t) (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (galerkinRhs ν S (a s)) s)
    (k : {m // m ∈ S}) :
    a t k = heatFactor ν t k • a 0 k -
      ∫ s in 0..t, heatFactor ν (t - s) k • projectedConvection S (a s) (a s) k := by
  let W s := heatFactor ν (t - s) k • a s k
  let F s := heatFactor ν (t - s) k • projectedConvection S (a s) (a s) k
  have hF : ContinuousOn F (Icc 0 t) :=
    continuousOn_heat_weighted k
      ((continuous_projectedConvection_diag S k).comp_continuousOn
        (fun s hs => (ha s hs).continuousAt.continuousWithinAt))
  have hder (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt W (-F s) s := by
    have hd := (mode_heat_deriv (ν := ν) (t := t) (s := s) k.val).smul (mode_deriv (ha s hs) k)
    convert hd using 1
    simp only [F, smul_sub, smul_neg, mul_smul]
    module
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hder s (uIcc_of_le h₀ ▸ hs)) (hF.neg.intervalIntegrable_of_Icc h₀)
  rw [intervalIntegral.integral_neg] at hFTC
  calc
    a t k = W t := by
      change a t k = Real.exp (-viscousRate ν k * (t - t)) • a t k
      simp only [sub_self, mul_zero, Real.exp_zero]
      funext i
      change a t k i = (1 : ℝ) • a t k i
      rw [Complex.real_smul, Complex.ofReal_one, one_mul]
    _ = W t - W 0 + W 0 := by abel
    _ = W 0 - ∫ s in 0..t, F s := by rw [← hFTC]; abel
    _ = _ := by simp [W, F]

def SolenoidalModes (S : Finset WaveVector) (a : ModeState S) : Prop :=
  ∀ k : {m // m ∈ S}, waveDot k (a k) = 0

/-- The Galerkin flow preserves the divergence constraint on the forward interval. -/
theorem galerkin_solenoidal {ν t : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (h₀ : 0 ≤ t) (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (galerkinRhs ν S (a s)) s)
    (hini : SolenoidalModes S (a 0)) : SolenoidalModes S (a t) := by
  intro k
  let F s := heatFactor ν (t - s) k • projectedConvection S (a s) (a s) k
  have hF : ContinuousOn F (Icc 0 t) :=
    continuousOn_heat_weighted k
      ((continuous_projectedConvection_diag S k).comp_continuousOn
        (fun s hs => (ha s hs).continuousAt.continuousWithinAt))
  have h := congrArg (waveDotCLM k.val) (galerkin_mode_duhamel h₀ ha k)
  change waveDotCLM k.val (a t k) = waveDotCLM k.val
    (heatFactor ν t k • a 0 k - ∫ s in 0..t, F s) at h
  rw [map_sub, map_smul, ← (waveDotCLM k.val).intervalIntegral_comp_comm
    (hF.intervalIntegrable_of_Icc h₀), waveDotCLM_apply, waveDotCLM_apply, hini k] at h
  have hzero (s : ℝ) : waveDotCLM k.val (F s) = 0 := by
    change waveDotCLM k.val (heatFactor ν (t - s) k • projectedConvection S (a s) (a s) k) = 0
    rw [map_smul, waveDotCLM_apply, projectedConvection, waveDot_lerayMode]
    exact smul_zero _
  have h0scalar : heatFactor ν t k • (0 : ℂ) = 0 := Complex.real_smul.trans (mul_zero _)
  simpa only [h0scalar, hzero, intervalIntegral.integral_zero, sub_zero] using h

/-- The constant Fourier coefficient is conserved. -/
theorem galerkin_zero_mode {ν t : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (ht : 0 ≤ t) (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (galerkinRhs ν S (a s)) s) :
    modeValue S (a t) 0 = modeValue S (a 0) 0 := by
  classical
  by_cases hk : (0 : WaveVector) ∈ S
  · rw [modeValue_of_mem _ hk, modeValue_of_mem _ hk]
    have h := galerkin_mode_duhamel ht ha ⟨0, hk⟩
    have hheat (s : ℝ) : heatFactor ν s 0 = 1 := by simp [heatFactor, viscousRate]
    have hzero (s : ℝ) :
        heatFactor ν (t - s) 0 • projectedConvection S (a s) (a s) 0 = (0 : ComplexVelocity) := by
      funext i
      change heatFactor ν (t - s) 0 • projectedConvection S (a s) (a s) 0 i = (0 : ℂ)
      simp [projectedConvection, Complex.real_smul]
    change a t ⟨0, hk⟩ = heatFactor ν t 0 • a 0 ⟨0, hk⟩ -
      ∫ s in 0..t, heatFactor ν (t - s) 0 • projectedConvection S (a s) (a s) 0 at h
    rw [h, hheat]
    simp only [hzero, intervalIntegral.integral_zero, sub_zero]
    funext i
    change (1 : ℝ) • a 0 ⟨0, hk⟩ i = _
    rw [Complex.real_smul, Complex.ofReal_one, one_mul]
  · simp [hk]

end NavierStokes
