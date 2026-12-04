import AffineInternalProjection
import HilbertAdjointCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniformly bounded strong projections approximate a continuous
    trajectory uniformly on a compact time interval. -/
theorem tendstoUniformlyOn_projection_of_continuous_trajectory
    {a b : ℝ} (Q : ℕ → E →L[ℝ] E) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ z, Tendsto (fun n => Q n z) atTop (𝓝 z))
    (z : ℝ → E) (hz : ContinuousOn z (Icc a b)) :
    TendstoUniformlyOn (fun n t => Q n (z t)) z atTop (Icc a b) := by
  have hK : IsCompact (z '' Icc a b) := isCompact_Icc.image_of_continuousOn hz
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_uniformly_small_projection_error hK Q hM hQ ε hε] with n hn t ht
  have h := hn (z t) ⟨t, ht, rfl⟩
  simpa only [dist_eq_norm] using h

/-- Strong projections converge uniformly on both the terminal adjoint
    trajectory and its image under the time-dependent adjoint operator. -/
theorem tendstoUniformlyOn_projection_of_adjoint_trajectory [CompleteSpace E]
    {a b : ℝ} (Q : ℕ → E →L[ℝ] E) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ z, Tendsto (fun n => Q n z) atTop (𝓝 z))
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (z : ℝ → E) (hz : ContinuousOn z (Icc a b)) :
    TendstoUniformlyOn (fun n t => Q n (z t)) z atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n t => Q n ((A t).adjoint (z t)))
        (fun t => (A t).adjoint (z t)) atTop (Icc a b) := by
  have hAz : ContinuousOn (fun t => (A t).adjoint (z t)) (Icc a b) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA).clm_apply hz
  exact ⟨tendstoUniformlyOn_projection_of_continuous_trajectory Q hM hQ z hz,
    tendstoUniformlyOn_projection_of_continuous_trajectory Q hM hQ _ hAz⟩

end NavierStokes
