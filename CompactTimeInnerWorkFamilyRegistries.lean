import ContinuousWorkFamilyRestartRegistries

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- A continuous source packet and a uniformly bounded family of
    continuous adjoints admit one finite registry for all signed works. -/
theorem exists_compactTime_innerWork_family_registries
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b ε δ frontier W : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hδ : 0 < δ) (hgap : 2 * ε < frontier)
    (source : ℝ → H) (adjoint : ι → ℝ → H)
    (hsource : ContinuousOn source (Icc a b))
    (hadjoint : ∀ i, ContinuousOn (adjoint i) (Icc a b))
    (hW : ∀ i t, t ∈ Icc a b → ‖adjoint i t‖ ≤ W) :
    let work (i : ι) (t : ℝ) := ⟪adjoint i t, source t⟫_ℝ
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, work j τ| →
          ∃ i : labels, ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, work j τ| := by
  intro work
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hsource
  let R := 1 + |B| + |W|
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hBR : B ≤ R := by dsimp only [R]; linarith [le_abs_self B, abs_nonneg W]
  have hWR : W ≤ R := by dsimp only [R]; linarith [le_abs_self W, abs_nonneg B]
  have hcont (i : ι) : ContinuousOn (work i) (Icc a b) := (hadjoint i).inner hsource
  have hbound (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : ‖work i t‖ ≤ R * R := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((hW i t ht).trans hWR) ((hB t ht).trans hBR) (norm_nonneg _) hR)
  exact exists_continuousBoundedWorkFamily_restart_registries hab hε hδ hgap (mul_nonneg hR hR)
    work hcont hbound

end NavierStokes
