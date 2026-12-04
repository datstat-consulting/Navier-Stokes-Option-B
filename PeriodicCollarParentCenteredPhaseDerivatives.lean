import PeriodicCollarParentContinuumFourierProfile
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open Set
open scoped ContDiff

namespace NavierStokes

/-- The Fourier phase expressed in terms of an atom's displacement from
    the physical chart center and the matching shell coordinates. -/
noncomputable def terminalCenteredFrequencyPhase (anchor ξ : Space) : ℂ :=
  Complex.exp (-frequencyUnit * ∑ l : Fin 3, (ξ l : ℂ) * (anchor l : ℂ))

private theorem contDiff_terminalCenteredFrequencyPhase_joint :
    ContDiff ℝ ∞ (fun z : Space × Space => terminalCenteredFrequencyPhase z.1 z.2) := by
  exact Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun i _ =>
    (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ i).comp contDiff_snd)).mul
      (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ i).comp contDiff_fst))))

theorem contDiff_terminalCenteredFrequencyPhase (anchor : Space) :
    ContDiff ℝ ∞ (terminalCenteredFrequencyPhase anchor) :=
  contDiff_terminalCenteredFrequencyPhase_joint.comp (contDiff_const.prodMk contDiff_id)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
/-- With spatial displacements and Fourier variables in fixed bounded
    sets, all phase derivatives are bounded uniformly over the sampled
    labels. -/
theorem exists_norm_iteratedFDeriv_terminalCenteredFrequencyPhase_le (m : ℕ) (A R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (anchor ξ : Space), ‖anchor‖ ≤ A → ‖ξ‖ ≤ R →
      ‖iteratedFDeriv ℝ m (terminalCenteredFrequencyPhase anchor) ξ‖ ≤ C := by
  let f (z : Space × Space) := terminalCenteredFrequencyPhase z.1 z.2
  let K := Metric.closedBall (0 : Space) A ×ˢ Metric.closedBall (0 : Space) R
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hf : ContDiff ℝ ∞ f := contDiff_terminalCenteredFrequencyPhase_joint
  have hd : Continuous (iteratedFDeriv ℝ m f) := hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro anchor ξ hAnchor hξ
  let L : Space →L[ℝ] Space × Space := ContinuousLinearMap.inr ℝ Space Space
  let p : Space × Space := (anchor, 0)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro y
    change ‖((0 : Space), y)‖ ≤ 1 * ‖y‖
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
  have hLX (x : Space) : L x + p = (anchor, x) := by simp [L, p]
  have hSet : L ξ + p ∈ K := by
    rw [hLX]
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hAnchor,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hξ⟩
  have hEq : terminalCenteredFrequencyPhase anchor = (fun z => f (z + p)) ∘ L := by
    funext x
    change _ = f (L x + p)
    rw [hLX]
  have hp : ContDiff ℝ ∞ (fun z : Space × Space => f (z + p)) := hf.comp (contDiff_id.add contDiff_const)
  rw [hEq, L.iteratedFDeriv_comp_right hp ξ (i := m) (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m f (L ξ + p)‖ * ‖L‖ ^ m := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ m f (L ξ + p)).norm_compContinuousLinearMap_le (fun _ : Fin m => L)
    _ ≤ ‖iteratedFDeriv ℝ m f (L ξ + p)‖ * 1 ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL _) (norm_nonneg _)
    _ ≤ _ := by simpa only [one_pow, mul_one] using (hB _ hSet).trans (le_max_right 0 B)

#print axioms exists_norm_iteratedFDeriv_terminalCenteredFrequencyPhase_le

end NavierStokes
