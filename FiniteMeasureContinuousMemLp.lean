import AffineBandlimitedHilbert

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

/-- A trajectory continuous on a compact set belongs to every time Lp
    space for a finite measure supported on that set. -/
theorem memLp_of_continuousOn_compact_support
    {H : Type*} [NormedAddCommGroup H] [SecondCountableTopology H]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {S : Set ℝ} (hS : IsCompact S)
    (hμ : ∀ᵐ t ∂μ, t ∈ S) {f : ℝ → H} (hf : ContinuousOn f S) (p : ℝ≥0∞) :
    MemLp f p μ := by
  have hmeas : AEStronglyMeasurable f (μ.restrict S) :=
    hf.aestronglyMeasurable hS.isClosed.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at hmeas
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf
  exact MemLp.of_bound hmeas C (hμ.mono (fun t ht => hC t ht))

end NavierStokes
