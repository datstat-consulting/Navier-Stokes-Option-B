import FiniteRestartDetectorRegistry

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A finite preselected registry detects signed residual work from any
    restart time, with an explicit loss set by the approximation tolerance. -/
theorem exists_finite_restart_work_registry {a b ε frontier : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (hgap : 2 * ε < frontier)
    (work : ℝ → ℝ) (hwork : ContinuousOn work (Icc a b)) :
    let primitive (t : ℝ) := ∫ τ in a..t, work τ
    ∃ anchors : Finset ℝ, ∃ records : Finset (ℝ × ℝ),
      (∀ s ∈ anchors, s ∈ Icc a b) ∧
      (∀ s t, (s, t) ∈ records ↔ s ∈ anchors ∧
        LowerResetUpperHit (fun q => |primitive q - primitive s|) a b ε (frontier - ε) t) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc r b, frontier < |∫ τ in r..t, work τ| →
        ∃ s ∈ anchors, ∃ q ∈ Ioo r t, (s, q) ∈ records ∧
          frontier - 2 * ε ≤ |∫ τ in r..q, work τ| := by
  classical
  intro primitive
  have hint : IntervalIntegrable work volume a b := hwork.intervalIntegrable_of_Icc hab
  have hcont : ContinuousOn primitive (Icc a b) := by
    simpa only [primitive, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : a ∈ uIcc a b)
  have hincrement (r t : ℝ) (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b) :
      primitive t - primitive r = ∫ τ in r..t, work τ := by
    have hleft : IntervalIntegrable work volume a r :=
      (hwork.mono (Icc_subset_Icc_right (hrt.trans htb))).intervalIntegrable_of_Icc har
    have hright : IntervalIntegrable work volume r t :=
      (hwork.mono (Icc_subset_Icc har htb)).intervalIntegrable_of_Icc hrt
    have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
    dsimp only [primitive]
    linarith only [hadd]
  obtain ⟨anchors, records, hanchors, hrecords, hdetect⟩ :=
    exists_finite_restart_detector_registry hε hgap primitive hcont
  refine ⟨anchors, records, hanchors, hrecords, ?_⟩
  intro r hr t ht hcharge
  have hcharge' : frontier < |primitive t - primitive r| := by
    rw [hincrement r t hr.1 ht.1 ht.2]
    exact hcharge
  obtain ⟨s, hs, q, hq, hrecord, hmass⟩ := hdetect r hr t ht hcharge'
  refine ⟨s, hs, q, hq, hrecord, ?_⟩
  rwa [hincrement r q hr.1 hq.1.le (hq.2.le.trans ht.2)] at hmass

end NavierStokes
