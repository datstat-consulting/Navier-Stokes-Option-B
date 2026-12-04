import L43PairedWorkFamily

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

/-- A uniform pointwise bound on continuous work tests yields finite
    registries for the entire family and every restart time. -/
theorem exists_pointwisePairedWorkFamily_restart_registries
    {ι : Type*} {a b ε δ frontier C : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hδ : 0 < δ) (hgap : 2 * ε < frontier) (hC : 0 ≤ C)
    (work : ι → ℝ → ℝ) (hwork : ∀ i, ContinuousOn (work i) (Icc a b))
    (hbound : ∀ i t, t ∈ Icc a b → ‖work i t‖ ≤ C)
    (primitive : ι → C(Icc a b, ℝ))
    (hprimitive : ∀ i t (ht : t ∈ Icc a b), primitive i ⟨t, ht⟩ = ∫ τ in a..t, work i τ) :
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, work j τ| →
          ∃ i : labels, ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
            (frontier - 2 * ε ≤ |∫ τ in r..q, work i τ|) ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, work j τ| := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hc : MemLp (fun _ : ℝ => C) (4 / 3) μ := memLp_const C
  let M := (eLpNorm (fun _ : ℝ => C) (4 / 3) μ).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hconst : eLpNorm (fun _ : ℝ => C) (4 / 3) μ = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hc.eLpNorm_lt_top.ne).symm
  have hgm (i : ι) : AEStronglyMeasurable (work i) μ := by
    apply ((hwork i).aestronglyMeasurable measurableSet_Icc).mono_measure
    exact Measure.restrict_mono_set _ Ioc_subset_Icc_self
  have hg (i : ι) : eLpNorm (work i) (4 / 3) μ ≤ ENNReal.ofReal M := by
    have hle : ∀ᵐ t ∂μ, ‖work i t‖ ≤ ‖(fun _ : ℝ => C) t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa only [Real.norm_of_nonneg hC] using hbound i t (Ioc_subset_Icc_self ht)
    exact (eLpNorm_mono_ae hle).trans_eq hconst
  exact exists_L43PairedWorkFamily_restart_registries hab hε hδ hgap hM work hwork hgm hg primitive hprimitive

end NavierStokes
