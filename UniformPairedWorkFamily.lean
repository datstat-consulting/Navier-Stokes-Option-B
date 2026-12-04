import UniformTraceTotalBounded
import TotallyBoundedPairedWorkFamily

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Uniform bounds and a common time modulus fix a finite work registry
    for all tests and all restart times in the family. -/
theorem exists_uniformTrace_pairedWorkFamily_restart_registries
    {ι : Type*} {a b ε δ frontier : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hδ : 0 < δ) (hgap : 2 * ε < frontier)
    (work : ι → ℝ → ℝ) (hwork : ∀ i, ContinuousOn (work i) (Icc a b))
    (primitive : ι → C(Icc a b, ℝ))
    (hprimitive : ∀ i t (ht : t ∈ Icc a b), primitive i ⟨t, ht⟩ = ∫ τ in a..t, work i τ)
    {M : ℝ} (hbound : ∀ i t, ‖primitive i t‖ ≤ M)
    (hequi : UniformEquicontinuous (fun i t => primitive i t)) :
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, work j τ| →
          ∃ i : labels, ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
            (frontier - 2 * ε ≤ |∫ τ in r..q, work i τ|) ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, work j τ| := by
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have htotal := totallyBounded_range_of_uniformTraceBounds primitive hbound hequi
  exact exists_totallyBoundedPairedWorkFamily_restart_registries hab hε hδ hgap work hwork primitive hprimitive htotal

end NavierStokes
