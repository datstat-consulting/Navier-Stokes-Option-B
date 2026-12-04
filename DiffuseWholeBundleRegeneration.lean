import DiffuseWholeBundleParent

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- One charge floor and window bound work for every whole-bundle parent
    satisfying the fixed-stage estimates. The first-crossing alternative
    itself remains a separate input. -/
theorem exists_wholeBundle_uniform_parent_bounds
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {C cap decay frontier dInitial SInitial : ℝ}
    (hC : 0 < C) (hcap : 0 < cap) (hdecay : 0 < decay) (hfrontier : 0 < frontier)
    (hdInitial : 0 < dInitial) (hSInitial : 0 ≤ SInitial) :
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
    ∀ (a b d S : ℝ), a ≤ b → 0 < S → b - a ≤ S → dMin ≤ d → S ≤ SMax →
    ∀ (y : ℝ → E) (q : ℝ → F), IntervalIntegrable q volume a b →
      (∀ t ∈ Icc a b, ‖q t‖ ≤ C * ‖y t‖ ^ 2) →
      (∀ t ∈ Icc a b, ‖y t‖ ≤ cap) → d ≤ ‖∫ t in a..b, q t‖ →
      let gap := min (S / 4) (d / (8 * C * cap ^ 2))
      ∃ t ∈ Icc a (b - gap), ∃ φ : E, ‖φ‖ = 1 ∧
        ⟪y t, φ⟫_ℝ = ‖y t‖ ∧ Real.sqrt (d / (4 * C * S)) ≤ ‖y t‖ ∧
        2 * dMin ≤ ‖y t‖ / 8 ∧
        max 0 (Real.log (frontier / ‖y t‖)) / decay ≤ SMax := by
  obtain ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, hregenerate⟩ :=
    exists_diffuse_parent_regeneration_bounds hC hdecay hfrontier hdInitial hSInitial
  refine ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, ?_⟩
  intro a b d S hab hS hwidth hd hSle y q hq hbound hcapY hcharge gap
  have hdpos : 0 < d := hdMin.1.trans_le hd
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hgapCharge : gap ≤ d / (8 * C * cap ^ 2) := min_le_right _ _
  obtain ⟨t, ht, φ, hφ, hpair, hA⟩ :=
    exists_wholeBundle_parent_before_terminal_gap hab hS hwidth hdpos hC hcap hgap hgapCharge
      y q hq hbound hcapY hcharge
  obtain ⟨_hpositive, hfloor, hwindow⟩ := hregenerate d S ‖y t‖ hd hS hSle hA
  exact ⟨t, ht, φ, hφ, hpair, hA, hfloor, hwindow⟩

end NavierStokes
