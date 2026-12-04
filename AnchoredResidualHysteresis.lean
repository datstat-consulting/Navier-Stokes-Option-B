import ContinuousResidualFirstHit
import StoppingTree

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A fixed finite family of continuous signed-work detectors has only
    finitely many upper hits when each repeated detector is reset below its
    lower frontier. Each detector may have its own fixed initial time. -/
theorem finite_of_anchoredResidual_hysteresis_hits
    {Event Label : Type*} [Finite Label] {a b : ℝ} (hab : a ≤ b)
    (anchor : Label → ℝ) (hanchor : ∀ i, anchor i ∈ Icc a b)
    (work : Label → ℝ → ℝ) (hwork : ∀ i, ContinuousOn (work i) (Icc a b))
    (time : Event → ℝ) (label : Event → Label)
    (lower upper : Label → ℝ) (hgap : ∀ i, lower i < upper i)
    (htime : ∀ v, time v ∈ Icc a b)
    (hhit : ∀ v, upper (label v) ≤ |∫ t in anchor (label v)..time v, work (label v) t|)
    (hreset : ∀ v w, v ≠ w → label v = label w →
      ∃ r ∈ Icc (min (time v) (time w)) (max (time v) (time w)),
        |∫ t in anchor (label v)..r, work (label v) t| ≤ lower (label v)) :
    (univ : Set Event).Finite := by
  let amp (i : Label) (t : ℝ) := |∫ τ in anchor i..t, work i τ|
  have hcont (i : Label) : ContinuousOn (amp i) (Icc a b) := by
    have hi : IntervalIntegrable (work i) volume a b :=
      (hwork i).intervalIntegrable_of_Icc hab
    have hc := intervalIntegral.continuousOn_primitive_interval' hi (by simpa only [uIcc_of_le hab] using hanchor i)
    simpa only [amp, uIcc_of_le hab] using hc.abs
  exact finite_of_continuous_hysteresis_hits hcont htime hgap hhit hreset

end NavierStokes
