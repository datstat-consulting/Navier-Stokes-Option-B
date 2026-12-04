import PointwisePairedWorkFamily

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

/-- Continuous work tests with one pointwise bound admit finite registries
    for all tests and all restart times on the compact interval. -/
theorem exists_continuousPairedWorkFamily_restart_registries
    {ι : Type*} {a b ε δ frontier C : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hδ : 0 < δ) (hgap : 2 * ε < frontier) (hC : 0 ≤ C)
    (work : ι → ℝ → ℝ) (hwork : ∀ i, ContinuousOn (work i) (Icc a b))
    (hbound : ∀ i t, t ∈ Icc a b → ‖work i t‖ ≤ C) :
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, work j τ| →
          ∃ i : labels, ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
            (frontier - 2 * ε ≤ |∫ τ in r..q, work i τ|) ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, work j τ| := by
  let primitive (i : ι) : C(Icc a b, ℝ) := ⟨fun t => ∫ τ in a..t, work i τ, by
    have hint : IntervalIntegrable (work i) volume a b := (hwork i).intervalIntegrable_of_Icc hab
    have hc : ContinuousOn (fun t => ∫ τ in a..t, work i τ) (Icc a b) := by
      simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hint
        (left_mem_uIcc : a ∈ uIcc a b)
    exact hc.restrict⟩
  have hprimitive (i : ι) (t : ℝ) (ht : t ∈ Icc a b) :
      primitive i ⟨t, ht⟩ = ∫ τ in a..t, work i τ := rfl
  exact exists_pointwisePairedWorkFamily_restart_registries hab hε hδ hgap hC work hwork hbound primitive hprimitive

end NavierStokes
