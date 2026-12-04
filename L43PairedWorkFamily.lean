import UniformPairedWorkFamily
import CompactTerminalTrace

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

/-- A uniform `L^(4/3)` work bound gives preselected finite restart
    registries for the whole work family on a compact time interval. -/
theorem exists_L43PairedWorkFamily_restart_registries
    {ι : Type*} {a b ε δ frontier M : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hδ : 0 < δ) (hgap : 2 * ε < frontier) (hM : 0 ≤ M)
    (work : ι → ℝ → ℝ) (hwork : ∀ i, ContinuousOn (work i) (Icc a b))
    (hgm : ∀ i, AEStronglyMeasurable (work i) (volume.restrict (Ioc a b)))
    (hg : ∀ i, eLpNorm (work i) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal M)
    (primitive : ι → C(Icc a b, ℝ))
    (hprimitive : ∀ i t (ht : t ∈ Icc a b), primitive i ⟨t, ht⟩ = ∫ τ in a..t, work i τ) :
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, work j τ| →
          ∃ i : labels, ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
            (frontier - 2 * ε ≤ |∫ τ in r..q, work i τ|) ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, work j τ| := by
  let totalPrimitive (i : ι) (t : ℝ) := ∫ τ in a..t, work i τ
  have hincrement (i : ι) (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      totalPrimitive i t - totalPrimitive i s = ∫ τ in s..t, work i τ := by
    have hleft : IntervalIntegrable (work i) volume a s :=
      ((hwork i).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hright : IntervalIntegrable (work i) volume s t :=
      ((hwork i).mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hst
    have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
    dsimp only [totalPrimitive]
    linarith only [hadd]
  have hmod := uniformEquicontinuous_of_L43_derivative_family hM totalPrimitive work hgm hg hincrement
  have heq : (fun i (t : Icc a b) => primitive i t) = (fun i (t : Icc a b) => totalPrimitive i t) := by
    funext i t
    exact hprimitive i t t.2
  have hequi : UniformEquicontinuous (fun i (t : Icc a b) => primitive i t) := by
    rw [heq]
    exact hmod
  have hbound (i : ι) (t : Icc a b) : ‖primitive i t‖ ≤ M * (b - a) ^ (1 / 4 : ℝ) := by
    have hsub : Ioc a (t : ℝ) ⊆ Ioc a b := Ioc_subset_Ioc_right t.2.2
    have hμ : volume.restrict (Ioc a (t : ℝ)) ≤ volume.restrict (Ioc a b) :=
      Measure.restrict_mono_set _ hsub
    have h := norm_intervalIntegral_le_L43 t.2.1 hM ((hgm i).mono_measure hμ)
      ((eLpNorm_mono_measure (work i) hμ).trans (hg i))
    have hpow : ((t : ℝ) - a) ^ (1 / 4 : ℝ) ≤ (b - a) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (sub_nonneg.mpr t.2.1) (sub_le_sub_right t.2.2 a) (by norm_num)
    rw [hprimitive i t t.2]
    exact h.trans (mul_le_mul_of_nonneg_left hpow hM)
  exact exists_uniformTrace_pairedWorkFamily_restart_registries hab hε hδ hgap work hwork primitive hprimitive hbound hequi

end NavierStokes
