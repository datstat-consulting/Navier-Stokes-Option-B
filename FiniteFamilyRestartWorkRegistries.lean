import FiniteRestartWorkRegistry

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A finite family of continuous work tests admits one preselected finite
    crossing registry per test, valid for every restart on the block. -/
theorem exists_finiteFamily_restart_work_registries
    {ι : Type*} {a b ε frontier : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hgap : 2 * ε < frontier) (labels : Finset ι)
    (work : ι → ℝ → ℝ) (hwork : ∀ i ∈ labels, ContinuousOn (work i) (Icc a b)) :
    ∃ (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ i : labels, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier < |∫ τ in r..t, work i τ| →
        ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
          frontier - 2 * ε ≤ |∫ τ in r..q, work i τ| := by
  classical
  have h (i : labels) :=
    exists_finite_restart_work_registry hab hε hgap (work i) (hwork i i.2)
  choose anchors records hanchors hrecords hdetect using h
  exact ⟨anchors, records, hdetect⟩

end NavierStokes
