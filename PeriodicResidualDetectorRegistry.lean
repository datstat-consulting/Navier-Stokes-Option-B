import PeriodicAffineSourceRegistry
import ContinuousResidualFirstHit

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Fixing the residual tests and their anchors produces a finite registry
    of reset-to-frontier crossings before any charged window is selected. -/
theorem exists_anchoredResidual_crossing_records {ι : Type*} {a b : ℝ}
    (hab : a ≤ b) (labels : Finset ι) (anchor : ι → ℝ)
    (hanchor : ∀ i ∈ labels, anchor i ∈ Icc a b)
    (work : ι → ℝ → ℝ) (hwork : ∀ i ∈ labels, ContinuousOn (work i) (Icc a b))
    (upper : ι → ℝ) (hupper : ∀ i ∈ labels, 0 < upper i) :
    let amplitude (i : ι) (t : ℝ) := |∫ τ in anchor i..t, work i τ|
    ∃ records : Finset (ι × ℝ),
      (∀ i t, (i, t) ∈ records ↔ i ∈ labels ∧
        LowerResetUpperHit (amplitude i) a b 0 (upper i) t) ∧
      ∀ i ∈ labels, ∀ t ∈ Icc (anchor i) b, upper i < amplitude i t →
        ∃ q ∈ Ioo (anchor i) t, (i, q) ∈ records := by
  classical
  intro amplitude
  have hcont (i : ι) (hi : i ∈ labels) : ContinuousOn (amplitude i) (Icc a b) := by
    have hint : IntervalIntegrable (work i) volume a b := (hwork i hi).intervalIntegrable_of_Icc hab
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint
      (by simpa only [uIcc_of_le hab] using hanchor i hi)
    simpa only [amplitude, uIcc_of_le hab] using hprim.abs
  let F := finite_lowerResetUpperHit_records labels amplitude (fun _ => 0) upper hcont hupper
  refine ⟨F.toFinset, fun i t => F.mem_toFinset, ?_⟩
  intro i hi t ht hcharge
  have hsub : Icc (anchor i) t ⊆ Icc a b := Icc_subset_Icc (hanchor i hi).1 ht.2
  have hstart : amplitude i (anchor i) < upper i := by
    simpa only [amplitude, intervalIntegral.integral_same, abs_zero] using hupper i hi
  obtain ⟨q, hq, hval, hearly⟩ := exists_first_crossing ht.1 ((hcont i hi).mono hsub)
    hstart hcharge.le
  have hqt : q < t := lt_of_le_of_ne hq.2 (fun heq => hcharge.ne (heq ▸ hval.symm))
  refine ⟨q, ⟨hq.1, hqt⟩, F.mem_toFinset.mpr ?_⟩
  refine ⟨hi, ⟨(hanchor i hi).1.trans hq.1.le, hq.2.trans ht.2⟩, hval,
    anchor i, ⟨(hanchor i hi).1, hq.1⟩, ?_, hearly⟩
  simp only [amplitude, intervalIntegral.integral_same, abs_zero, le_refl]

end NavierStokes
