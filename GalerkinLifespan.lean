import GalerkinMassBound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Common forward lifespan for finite spectral truncations

We solve an auxiliary ODE with a smooth compactly supported vector field on a
larger time interval. The Fourier mass estimate keeps its trajectory in the
region where that vector field agrees with the Galerkin equation.
-/

open Set
open scoped ContDiff

namespace NavierStokes

theorem norm_le_modeMass {S : Finset WaveVector} (a : ModeState S) : ‖a‖ ≤ modeMass S a := by
  refine (pi_norm_le_iff_of_nonneg (modeMass_nonneg a)).mpr fun k => ?_
  rw [← modeValue_of_mem a k.property]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (modeValue S a j)) k.property

private theorem exists_compactSupport_ode {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E}
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) {T : ℝ} (hT : 0 ≤ T) (x : E) :
    ∃ a : ℝ → E, a 0 = x ∧ ∀ t ∈ Ioo (-1 : ℝ) (T + 1), HasDerivAt a (f (a t)) t := by
  obtain ⟨K, hK⟩ := hf.lipschitzWith_of_hasCompactSupport hcompact (by simp)
  obtain ⟨L, hL⟩ := hcompact.exists_bound_of_continuous hf.continuous
  let L' : NNReal := ⟨L, (norm_nonneg (f x)).trans (hL x)⟩
  let t₀ : Icc (-1 : ℝ) (T + 1) := ⟨0, by constructor <;> linarith⟩
  let A : NNReal := ⟨L' * max (T + 1) 1, mul_nonneg L'.2 (by linarith [le_max_right (T + 1) (1 : ℝ)])⟩
  have hPicard : IsPicardLindelof (fun _ => f) t₀ x A 0 L' K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ y _ => hL y, ?_⟩
    change L * max (T + 1 - 0) (0 - -1) ≤ L * max (T + 1) 1 - 0
    simp
  obtain ⟨a, h₀, ha⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (show x ∈ Metric.closedBall x (↑(0 : NNReal)) by simp)
  exact ⟨a, h₀, fun t ht => (ha t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- Every finite Galerkin truncation with sufficiently small initial mass for the given
time interval exists throughout that interval. The smallness condition is cutoff independent. -/
theorem exists_galerkin_on_of_mass {ν T B : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (S : Finset WaveVector) (a₀ : ModeState S)
    (hsmall : modeMass S a₀ + (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt T < B) :
    ∃ a : ℝ → ModeState S, a 0 = a₀ ∧
      ContDiffOn ℝ ∞ a (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt a (galerkinRhs ν S (a t)) t) ∧
      ∀ t ∈ Icc 0 T, modeMass S (a t) < B := by
  have hB : 0 < B := by
    exact (add_nonneg (modeMass_nonneg a₀) (by positivity)).trans_lt hsmall
  let bump : ContDiffBump (0 : ModeState S) :=
    ⟨B, B + 1, hB, by linarith⟩
  let f := fun a : ModeState S => bump a • galerkinRhs ν S a
  have hf : ContDiff ℝ ∞ f := bump.contDiff.smul (smooth_galerkinRhs ν S)
  have hf' : HasCompactSupport f := bump.hasCompactSupport.smul_right
  obtain ⟨a, h₀, ha⟩ := exists_compactSupport_ode hf hf' hT a₀
  have hsub : Icc 0 T ⊆ Ioo (-1 : ℝ) (T + 1) := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn a (Icc 0 T) := fun t ht =>
    (ha t (hsub ht)).continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) (hm : modeMass S (a t) ≤ B) :
      HasDerivAt a (galerkinRhs ν S (a t)) t := by
    have hb : a t ∈ Metric.closedBall 0 bump.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_modeMass (a t)).trans hm
    have he : f (a t) = galerkinRhs ν S (a t) := by
      change bump (a t) • galerkinRhs ν S (a t) = _
      rw [bump.one_of_mem_closedBall hb]
      funext k i
      change (1 : ℝ) • galerkinRhs ν S (a t) k i = _
      rw [Complex.real_smul, Complex.ofReal_one, one_mul]
    exact he ▸ ha t (hsub ht)
  have hmass := galerkin_modeMass_lt hν hcont hder (by rw [h₀]; exact hsmall)
  exact ⟨a, h₀, (smooth_autonomous_ode_on hf isOpen_Ioo ha).mono hsub,
    fun t ht => hder t ht (hmass t ht).le, hmass⟩

noncomputable def fourierMassTime (ν M B : ℝ) : ℝ :=
  ((B - M) * Real.sqrt ν / (48 * B ^ 2)) ^ 2

theorem fourierMassTime_pos {ν M B : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hMB : M < B) :
    0 < fourierMassTime ν M B := by
  have hB := hM.trans_lt hMB
  have hmargin := sub_pos.mpr hMB
  unfold fourierMassTime
  positivity

theorem fourierMassTime_small {ν M B : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hMB : M < B) :
    M + (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt (fourierMassTime ν M B) < B := by
  have hB := hM.trans_lt hMB
  have hmargin := sub_pos.mpr hMB
  rw [fourierMassTime, Real.sqrt_sq (by positivity)]
  have he : (24 * B ^ 2 / Real.sqrt ν) * ((B - M) * Real.sqrt ν / (48 * B ^ 2)) = (B - M) / 2 := by
    field_simp [hB.ne', (Real.sqrt_pos.2 hν).ne']
    ring
  rw [he]
  linarith

/-- A common lifespan for all finite Galerkin truncations with initial Fourier mass at most `M`. -/
theorem exists_uniform_galerkin_lifespan {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) :
    ∃ T > (0 : ℝ), ∀ (S : Finset WaveVector) (a₀ : ModeState S), modeMass S a₀ ≤ M →
      ∃ a : ℝ → ModeState S, a 0 = a₀ ∧
        ContDiffOn ℝ ∞ a (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt a (galerkinRhs ν S (a t)) t) ∧
        ∀ t ∈ Icc 0 T, modeMass S (a t) < M + 1 := by
  have hMB : M < M + 1 := by linarith
  have hT := fourierMassTime_pos hν hM hMB
  refine ⟨fourierMassTime ν M (M + 1), hT, fun S a₀ h₀ => exists_galerkin_on_of_mass hν hT.le S a₀ ?_⟩
  exact (add_le_add h₀ le_rfl).trans_lt (fourierMassTime_small hν hM hMB)

end NavierStokes
