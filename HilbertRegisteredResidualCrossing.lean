import HilbertThreeWorkAmplitudeCrossing
import PairedResidualWorkRegistries

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- Preselected residual registries for a bounded state and decaying
    projected adjoint identify a recorded event whenever high work does not
    carry the crossing charge. -/
theorem exists_projected_registeredResidual_crossing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b κ frontier cap C₀ : ℝ} (hab : a < b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hC₀ : 0 < C₀)
    (L : H →L[ℝ] H) (hL : ‖L‖ ≤ 1) (U z : ℝ → H)
    (hc : ContinuousOn (fun t => ⟪U t, L (z t)⟫_ℝ) (Icc a b))
    (hU : ∀ t ∈ Icc a b, ‖U t‖ ≤ cap)
    (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ C₀ * Real.exp (-κ * (b - t)))
    (hhit : frontier ≤ |⟪U b, L (z b)⟫_ℝ|)
    (high shell leak : ℝ → ℝ) (hhigh : IntervalIntegrable high volume a b)
    (hshell : ContinuousOn shell (Icc a b)) (hleak : ContinuousOn leak (Icc a b))
    (hbalance : ∀ r ∈ Ioo a b, ⟪U b, L (z b)⟫_ℝ - ⟪U r, L (z r)⟫_ℝ =
      (∫ t in r..b, high t) + (∫ t in r..b, shell t) + ∫ t in r..b, leak t) :
    ∃ (shellAnchors leakAnchors : Finset ℝ) (shellRecords leakRecords : Finset (ℝ × ℝ)),
      frontier / 2 ≤ |⟪U a, L (z a)⟫_ℝ| ∨
        ∃ r ∈ Ioo a b, |⟪U r, L (z r)⟫_ℝ| = frontier / 2 ∧
          (∀ t ∈ Ioc r b, frontier / 2 < |⟪U t, L (z t)⟫_ℝ|) ∧
          b - r ≤ Real.log (2 * (cap * C₀) / frontier) / κ ∧
          (frontier / 4 ≤ |∫ t in r..b, high t| ∨
            (∃ s ∈ shellAnchors, ∃ q ∈ Ioo r b, (s, q) ∈ shellRecords ∧
              frontier / 32 ≤ |∫ t in r..q, shell t|) ∨
            (∃ s ∈ leakAnchors, ∃ q ∈ Ioo r b, (s, q) ∈ leakRecords ∧
              frontier / 32 ≤ |∫ t in r..q, leak t|)) := by
  obtain ⟨shellAnchors, leakAnchors, shellRecords, leakRecords, hregistries⟩ :=
    exists_pairedResidual_work_registries hab.le hfrontier shell leak hshell hleak
  refine ⟨shellAnchors, leakAnchors, shellRecords, leakRecords, ?_⟩
  obtain hreset | ⟨r, hr, hhalf, hafter, hwindow, hbranch⟩ :=
    exists_projected_threeWork_crossing hab hκ hfrontier hcap hC₀ L hL U z hc hU hdecay hhit
      high shell leak hhigh (hshell.intervalIntegrable_of_Icc hab.le)
      (hleak.intervalIntegrable_of_Icc hab.le) hbalance
  · exact Or.inl hreset
  · refine Or.inr ⟨r, hr, hhalf, hafter, hwindow, ?_⟩
    rcases hbranch with hhighWork | hshellWork | hleakWork
    · exact Or.inl hhighWork
    · exact Or.inr (Or.inl ((hregistries r ⟨hr.1.le, hr.2.le⟩ b ⟨hr.2.le, le_rfl⟩).1 hshellWork))
    · exact Or.inr (Or.inr ((hregistries r ⟨hr.1.le, hr.2.le⟩ b ⟨hr.2.le, le_rfl⟩).2 hleakWork))

end NavierStokes
