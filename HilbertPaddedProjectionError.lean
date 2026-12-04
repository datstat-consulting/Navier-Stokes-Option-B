import HilbertCompactProjectionTrajectory

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- This padded compression expression tends to zero uniformly along a
    continuous detector trajectory under strong, uniformly bounded projection
    convergence. For self-adjoint projections it is the adjoint error of
    the padded Galerkin compression. -/
theorem tendstoUniformlyOn_padded_projection_adjoint_error
    {a b : ℝ} (Q : ℕ → E →L[ℝ] E) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ z, Tendsto (fun n => Q n z) atTop (𝓝 z))
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (κ : ℝ) (z : ℝ → E) (hz : ContinuousOn z (Icc a b)) :
    TendstoUniformlyOn
      (fun n t => (A t).adjoint (z t) - Q n ((A t).adjoint (Q n (z t))) -
        κ • (z t - Q n (z t))) (fun _ => 0) atTop (Icc a b) := by
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let D := max 0 D₀
  have hD : 0 ≤ D := le_max_left _ _
  have hAnorm (t : ℝ) (ht : t ∈ Icc a b) : ‖(A t).adjoint‖ ≤ D := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (hD₀ t ht).trans (le_max_right _ _)
  obtain ⟨hzProj, hAzProj⟩ := tendstoUniformlyOn_projection_of_adjoint_trajectory Q hM hQ A hA z hz
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let C := (M : ℝ) * D + |κ| + 2
  have hC : 0 < C := by dsimp only [C]; positivity
  let η := ε / C
  have hη : 0 < η := div_pos hε hC
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hzProj η hη,
    Metric.tendstoUniformlyOn_iff.mp hAzProj η hη] with n hnz hnAz t ht
  have hzerr : ‖z t - Q n (z t)‖ < η := by
    simpa only [dist_eq_norm] using hnz t ht
  have hAzerr : ‖(A t).adjoint (z t) - Q n ((A t).adjoint (z t))‖ < η := by
    simpa only [dist_eq_norm] using hnAz t ht
  have hmid : ‖Q n ((A t).adjoint (z t - Q n (z t)))‖ ≤
      ((M : ℝ) * D) * ‖z t - Q n (z t)‖ := by
    calc
      _ ≤ ‖Q n‖ * ‖(A t).adjoint (z t - Q n (z t))‖ := (Q n).le_opNorm _
      _ ≤ (M : ℝ) * (D * ‖z t - Q n (z t)‖) :=
        mul_le_mul (hM n) (((A t).adjoint.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hAnorm t ht) (norm_nonneg _)))
          (norm_nonneg _) M.2
      _ = _ := by ring
  have hE : (A t).adjoint (z t) - Q n ((A t).adjoint (Q n (z t))) -
      κ • (z t - Q n (z t)) =
      ((A t).adjoint (z t) - Q n ((A t).adjoint (z t))) +
        Q n ((A t).adjoint (z t - Q n (z t))) - κ • (z t - Q n (z t)) := by
    simp only [map_sub]
    abel
  have hmd : 0 ≤ (M : ℝ) * D := mul_nonneg M.2 hD
  have hmiddle : ((M : ℝ) * D) * ‖z t - Q n (z t)‖ ≤ ((M : ℝ) * D) * η :=
    mul_le_mul_of_nonneg_left hzerr.le hmd
  have hkappa : |κ| * ‖z t - Q n (z t)‖ ≤ |κ| * η :=
    mul_le_mul_of_nonneg_left hzerr.le (abs_nonneg κ)
  have hcost : η + ((M : ℝ) * D) * η + |κ| * η < ε := by
    have hηC : η * C = ε := by dsimp only [η]; field_simp
    dsimp only [C] at hηC
    nlinarith only [hηC, hη]
  simp only [dist_eq_norm, zero_sub, norm_neg]
  rw [hE]
  calc
    _ ≤ ‖(A t).adjoint (z t) - Q n ((A t).adjoint (z t))‖ +
        ‖Q n ((A t).adjoint (z t - Q n (z t)))‖ + ‖κ • (z t - Q n (z t))‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖(A t).adjoint (z t) - Q n ((A t).adjoint (z t))‖ +
        ((M : ℝ) * D) * ‖z t - Q n (z t)‖ + |κ| * ‖z t - Q n (z t)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (add_le_add le_rfl hmid) le_rfl
    _ < η + ((M : ℝ) * D) * η + |κ| * η := by linarith only [hAzerr, hmiddle, hkappa]
    _ < ε := hcost

end NavierStokes
