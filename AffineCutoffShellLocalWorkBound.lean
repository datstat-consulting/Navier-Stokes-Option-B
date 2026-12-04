import AffineCutoffShellTransposition
import IntervalWorkSplit

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
/-- The shell work only tests the uncut velocity on the transition region.
    Its velocity contribution is bounded in spatial L² after derivatives
    are transferred to the cutoff coefficients and test. -/
theorem abs_integral_affineCutoffShell_work_le_shell_velocity_and_pressure
    (ν σ t : ℝ) (e : Space ≃L[ℝ] Space) {χ : Space → ℝ} {low Ψ : Space → Space}
    {W : Velocity} {p : Pressure} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hlow : ContDiff ℝ 1 low) (hΨ : ContDiff ℝ 1 Ψ)
    (hW : ContDiff ℝ 1 (fun x => W (x, t))) (hp : Continuous (fun x => p (x, t)))
    (S : Set Space)
    (hS : ∀ x ∉ S, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ χ =ᶠ[𝓝 x] fun _ => c)
    (hWlp : MemLp (fun x => W (x, t)) 2 (volume.restrict S))
    (hDlp : MemLp (affineCutoffShellVelocityDetector e ν χ low Ψ) 2 (volume.restrict S)) :
    |∫ x, dotVelocity (Ψ x) (affineLowFrequencyCutoffResidual e ν σ χ W p low (x, t))| ≤
      3 * (Real.sqrt (∫ x in S, ‖affineCutoffShellVelocityDetector e ν χ low Ψ x‖ ^ 2) *
        Real.sqrt (∫ x in S, ‖W (x, t)‖ ^ 2)) +
      |∫ x, dotVelocity (Ψ x) ((σ * p (x, t)) • (fun i => fderiv ℝ χ x (basis i)))| := by
  let d := affineCutoffShellVelocityDetector e ν χ low Ψ
  let f (x : Space) := W (x, t)
  let μ := volume.restrict S
  have hdzero (x : Space) (hx : x ∉ S) : d x = 0 := by
    obtain ⟨c, hc, hconst⟩ := hS x hx
    exact affineCutoffShellVelocityDetector_zero_of_locally_constant e ν hc hconst
  have hlocal : (∫ x, dotVelocity (d x) (f x)) = ∫ x in S, dotVelocity (d x) (f x) := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hdzero x hx, dotVelocity])
  have hpairs := (hDlp.norm.integrable_mul hWlp.norm).const_mul (3 : ℝ)
  have hmeas : AEStronglyMeasurable (fun x => dotVelocity (d x) (f x)) μ :=
    (continuous_dotVelocity continuous_fst continuous_snd).comp_aestronglyMeasurable
      (hDlp.aestronglyMeasurable.prodMk hWlp.aestronglyMeasurable)
  have hpair : Integrable (fun x => dotVelocity (d x) (f x)) μ := hpairs.mono' hmeas
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_dotVelocity_le _ _)
  have hDnorm : MemLp (fun x => ‖d x‖) (ENNReal.ofReal 2) μ := by simpa using hDlp.norm
  have hWnorm : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ := by simpa using hWlp.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => norm_nonneg (d x)) (Eventually.of_forall fun x => norm_nonneg (f x)) hDnorm hWnorm
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hlocalBound : |∫ x, dotVelocity (d x) (f x)| ≤
      3 * (Real.sqrt (∫ x in S, ‖d x‖ ^ 2) * Real.sqrt (∫ x in S, ‖f x‖ ^ 2)) := by
    rw [hlocal]
    change |∫ x, dotVelocity (d x) (f x) ∂μ| ≤ _
    calc
      _ ≤ ∫ x, |dotVelocity (d x) (f x)| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := μ) (fun x => dotVelocity (d x) (f x)))
      _ ≤ ∫ x, (3 : ℝ) * (‖d x‖ * ‖f x‖) ∂μ := by
        apply integral_mono_ae hpair.abs hpairs
        exact Eventually.of_forall fun x => abs_dotVelocity_le _ _
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hcs (by norm_num)
  rw [integral_affineCutoffShell_work_eq_velocityDetector_add_pressure ν σ t e hχ hc hlow hΨ hW hp]
  exact (abs_add_le _ _).trans (add_le_add hlocalBound le_rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
/-- A velocity tail and a pressure-shell work budget absorb the exact
    cutoff-shell term over a normalized time window. -/
theorem abs_interval_affineCutoffShell_work_le_shell_budgets
    {a b ν σ Z E B : ℝ} (hab : a ≤ b)
    (e : ℝ → Space ≃L[ℝ] Space) (χ : Space → ℝ) (low Ψ : ℝ → Space → Space)
    (W : Velocity) (p : Pressure) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (S : Set Space) (hS : ∀ x ∉ S, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ χ =ᶠ[𝓝 x] fun _ => c)
    (hZ : 0 ≤ Z) :
    let detector (t : ℝ) := affineCutoffShellVelocityDetector (e t) ν χ (low t) (Ψ t)
    let work (t : ℝ) := ∫ x, dotVelocity (Ψ t x) (affineLowFrequencyCutoffResidual (e t) ν σ χ W p (low t) (x, t))
    ContinuousOn work (Icc a b) →
    (∀ t ∈ Icc a b, ContDiff ℝ 1 (low t) ∧ ContDiff ℝ 1 (Ψ t) ∧
      ContDiff ℝ 1 (fun x => W (x, t)) ∧ Continuous (fun x => p (x, t))) →
    (∀ t ∈ Icc a b, MemLp (detector t) 2 (volume.restrict S) ∧
      MemLp (fun x => W (x, t)) 2 (volume.restrict S)) →
    (∀ t ∈ Icc a b, Real.sqrt (∫ x in S, ‖detector t x‖ ^ 2) ≤ Z ∧
      Real.sqrt (∫ x in S, ‖W (x, t)‖ ^ 2) ≤ E ∧
      |∫ x, dotVelocity (Ψ t x) ((σ * p (x, t)) • (fun i => fderiv ℝ χ x (basis i)))| ≤ B) →
      |∫ t in a..b, work t| ≤ (b - a) * (3 * (Z * E) + B) := by
  intro detector work hwork hsmooth hLp hbudget
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : |work t| ≤ 3 * (Z * E) + B := by
    obtain ⟨hlow, hΨ, hW, hp⟩ := hsmooth t ht
    obtain ⟨hd, hw⟩ := hLp t ht
    obtain ⟨hdZ, hwE, hpB⟩ := hbudget t ht
    exact (abs_integral_affineCutoffShell_work_le_shell_velocity_and_pressure ν σ t (e t) hχ hc
      hlow hΨ hW hp S hS hw hd).trans
      (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hdZ hwE (Real.sqrt_nonneg _) hZ) (by norm_num)) hpB)
  calc
    _ ≤ ∫ t in a..b, |work t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := work) hab
    _ ≤ ∫ _ in a..b, (3 * (Z * E) + B) := intervalIntegral.integral_mono_on hab
      (hwork.abs.intervalIntegrable_of_Icc hab) intervalIntegrable_const hpoint
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

end NavierStokes
