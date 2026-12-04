import TotallyBoundedScalarTestNet
import FiniteFamilyPairedWorkRegistries

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A totally bounded family of work primitives admits preselected finite work
    registries that detect every charged restart in the family. -/
theorem exists_totallyBoundedPairedWorkFamily_restart_registries
    {ι : Type*} {a b ε δ frontier : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hδ : 0 < δ) (hgap : 2 * ε < frontier)
    (work : ι → ℝ → ℝ) (hwork : ∀ i, ContinuousOn (work i) (Icc a b))
    (primitive : ι → C(Icc a b, ℝ))
    (hprimitive : ∀ i t (ht : t ∈ Icc a b), primitive i ⟨t, ht⟩ = ∫ τ in a..t, work i τ) :
    letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    TotallyBounded (range primitive) →
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, work j τ| →
          ∃ i : labels, ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
            (frontier - 2 * ε ≤ |∫ τ in r..q, work i τ|) ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, work j τ| := by
  classical
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  intro htotal
  obtain ⟨tests, htests, hnet⟩ := exists_totallyBounded_scalarTest_uniform_net (range primitive) htotal hδ
  have hrep (g : tests) : ∃ i, primitive i = g.1 := htests g g.2
  choose select hselect using hrep
  let labels : Finset ι := Finset.univ.image select
  obtain ⟨anchors, records, hregister⟩ :=
    exists_finiteFamily_paired_approximate_work_registries hab hε hgap labels work (fun i _ => hwork i)
  refine ⟨labels, anchors, records, ?_⟩
  intro j r hr t ht hcharge
  obtain ⟨g, hg, happrox⟩ := hnet (primitive j) ⟨j, rfl⟩
  let g' : tests := ⟨g, hg⟩
  have hi : select g' ∈ labels := Finset.mem_image.mpr ⟨g', Finset.mem_univ _, rfl⟩
  let i : labels := ⟨select g', hi⟩
  have happrox' (v : ℝ) (hv : v ∈ Icc a b) :
      |(∫ τ in a..v, work j τ) - ∫ τ in a..v, work i τ| ≤ δ := by
    have h := (happrox ⟨v, hv⟩).le
    have heq : g = primitive i := (hselect g').symm
    rw [heq, hprimitive, hprimitive] at h
    exact h
  let f (v : ℝ) := ∫ τ in a..v, work j τ
  have hincrement (v : ℝ) (hrv : r ≤ v) (hvb : v ≤ b) :
      f v - f r = ∫ τ in r..v, work j τ := by
    have hleft : IntervalIntegrable (work j) volume a r :=
      ((hwork j).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hright : IntervalIntegrable (work j) volume r v :=
      ((hwork j).mono (Icc_subset_Icc hr.1 hvb)).intervalIntegrable_of_Icc hrv
    have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
    dsimp only [f]
    linarith only [hadd]
  have hcharge' : frontier + 2 * δ < |f t - f r| := by
    rwa [hincrement t ht.1 ht.2]
  obtain ⟨s, hs, q, hq, hrecord, hsample, hmass⟩ := hregister i f happrox' r hr t ht hcharge'
  refine ⟨i, s, hs, q, hq, hrecord, hsample, ?_⟩
  rwa [hincrement q hq.1.le (hq.2.le.trans ht.2)] at hmass

end NavierStokes
