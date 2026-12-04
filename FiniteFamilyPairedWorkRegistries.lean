import FiniteFamilyRestartWorkRegistries
import RestartedAmplitudeApproximation

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- If a moving work primitive is uniformly approximated by one member of
    a fixed finite family, its restarted charge selects that member's
    preassigned registry, with charges retained for both the original
    test and the registry test. -/
theorem exists_finiteFamily_paired_approximate_work_registries
    {ι : Type*} {a b ε δ frontier : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hgap : 2 * ε < frontier) (labels : Finset ι)
    (work : ι → ℝ → ℝ) (hwork : ∀ i ∈ labels, ContinuousOn (work i) (Icc a b)) :
    ∃ (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ (i : labels) (f : ℝ → ℝ),
        (∀ t ∈ Icc a b, |f t - ∫ τ in a..t, work i τ| ≤ δ) →
        ∀ r ∈ Icc a b, ∀ t ∈ Icc r b, frontier + 2 * δ < |f t - f r| →
          ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
            (frontier - 2 * ε ≤ |∫ v in r..q, work i v|) ∧
            frontier - 2 * ε - 2 * δ ≤ |f q - f r| := by
  classical
  obtain ⟨anchors, records, hdetect⟩ :=
    exists_finiteFamily_restart_work_registries hab hε hgap labels work hwork
  refine ⟨anchors, records, ?_⟩
  intro i f happrox r hr t ht hcharge
  let primitive (v : ℝ) := ∫ τ in a..v, work i τ
  have hincrement (v : ℝ) (hrv : r ≤ v) (hvb : v ≤ b) :
      primitive v - primitive r = ∫ τ in r..v, work i τ := by
    have hleft : IntervalIntegrable (work i) volume a r :=
      ((hwork i i.2).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hright : IntervalIntegrable (work i) volume r v :=
      ((hwork i i.2).mono (Icc_subset_Icc hr.1 hvb)).intervalIntegrable_of_Icc hrv
    have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
    dsimp only [primitive]
    linarith only [hadd]
  have ht' : t ∈ Icc a b := ⟨hr.1.trans ht.1, ht.2⟩
  have herr := restarted_amplitude_error_le (f := f) (g := primitive) (r := r) (t := t)
    (happrox r hr) (happrox t ht')
  change abs (|f t - f r| - |primitive t - primitive r|) ≤ 2 * δ at herr
  rw [hincrement t ht.1 ht.2] at herr
  have hworkCharge : frontier < |∫ τ in r..t, work i τ| := by
    have h := (abs_le.mp herr).2
    linarith
  obtain ⟨s, hs, q, hq, hrecord, hmass⟩ := hdetect i r hr t ht hworkCharge
  refine ⟨s, hs, q, hq, hrecord, hmass, ?_⟩
  have hq' : q ∈ Icc a b := ⟨hr.1.trans hq.1.le, hq.2.le.trans ht.2⟩
  have herr' := restarted_amplitude_error_le (f := f) (g := primitive) (r := r) (t := q)
    (happrox r hr) (happrox q hq')
  change abs (|f q - f r| - |primitive q - primitive r|) ≤ 2 * δ at herr'
  rw [hincrement q hq.1.le (hq.2.le.trans ht.2)] at herr'
  have h := (abs_le.mp herr').1
  linarith

end NavierStokes
