import AffineCutoffExhaustion

open Set
open scoped ContDiff Topology

namespace NavierStokes

/-- A fixed drift profile and width enclose the support of a prescribed
    fixed-width state cutoff at every positive root scale. -/
theorem exists_fixedWidthDriftCutoff_plateau
    {χ₀ : Space → ℝ} (hχ₀c : HasCompactSupport χ₀) {W : ℝ} (hW : 0 < W) :
    ∃ Wdrift > (0 : ℝ), ∃ ζ₀ : Space → ℝ,
      ContDiff ℝ ∞ ζ₀ ∧ HasCompactSupport ζ₀ ∧ (∀ x, |ζ₀ x| ≤ 1) ∧
      ∀ {a : ℝ}, 0 < a →
        ∀ x ∈ tsupport (scaledCutoff (a / W) χ₀), scaledCutoff (a / Wdrift) ζ₀ x = 1 := by
  obtain ⟨R₀, hR₀⟩ := hχ₀c.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let Wdrift := W / R
  have hWdrift : 0 < Wdrift := div_pos hW hR
  obtain ⟨ζ₀, _, hζ₀, hζ₀c, _, hζ₀bound, hζ₀one, _⟩ := exists_affine_energy_cutoff
  refine ⟨Wdrift, hWdrift, ζ₀, hζ₀, hζ₀c, hζ₀bound, ?_⟩
  intro a ha x hx
  let r := a / W
  have hr : 0 < r := div_pos ha hW
  let L : Space →L[ℝ] Space := r⁻¹ • ContinuousLinearMap.id ℝ Space
  have hPreimage : tsupport (scaledCutoff r χ₀) ⊆ L ⁻¹' tsupport χ₀ := by
    apply closure_minimal _ ((isClosed_tsupport χ₀).preimage L.continuous)
    intro y hy
    exact subset_tsupport χ₀ (show χ₀ (L y) ≠ 0 from hy)
  have hX : ‖L x‖ ≤ R := (hR₀ _ (hPreimage hx)).trans (le_max_right _ _)
  change ‖r⁻¹ • x‖ ≤ R at hX
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul] at hX
  have hBound : ‖x‖ ≤ r * R := ((div_le_iff₀ hr).mp hX).trans_eq (mul_comm _ _)
  have hWidth : a / Wdrift = r * R := by
    dsimp only [Wdrift, r]
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  apply scaledCutoff_eq_one_of_norm_le hζ₀one (div_pos ha hWdrift)
  rw [hWidth]
  exact hBound

#print axioms exists_fixedWidthDriftCutoff_plateau

end NavierStokes
