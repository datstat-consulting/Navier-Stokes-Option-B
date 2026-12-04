import IntervalWorkSplit
import HilbertForcedAdjointSubspace

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Project a charged detector onto a closed channel: either the channel
    forcing or its explicitly retained complementary forcing has half the work. -/
theorem projected_detector_work_split
    {a b δ : ℝ} (hab : a ≤ b) (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (y g : ℝ → E) (hy : ContinuousOn y (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hcharge : δ ≤ |∫ t in a..b, ⟪y t, g t⟫_ℝ|) :
    let gp (t : ℝ) := W.starProjection (g t)
    ContinuousOn gp (Icc a b) ∧
      (∀ t, gp t ∈ W ∧ ‖gp t‖ ≤ ‖g t‖) ∧
      (δ / 2 ≤ |∫ t in a..b, ⟪y t, gp t⟫_ℝ| ∨
       δ / 2 ≤ |∫ t in a..b, ⟪y t, g t - gp t⟫_ℝ|) := by
  intro gp
  have hgp : ContinuousOn gp (Icc a b) := W.starProjection.continuous.comp_continuousOn hg
  have hp : ContinuousOn (fun t => ⟪y t, gp t⟫_ℝ) (Icc a b) := hy.inner hgp
  have hc : ContinuousOn (fun t => ⟪y t, g t - gp t⟫_ℝ) (Icc a b) := hy.inner (hg.sub hgp)
  have heq : (∫ t in a..b, ⟪y t, gp t⟫_ℝ + ⟪y t, g t - gp t⟫_ℝ) =
      ∫ t in a..b, ⟪y t, g t⟫_ℝ := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [inner_sub_right]
    ring
  have hwork : δ ≤ |∫ t in a..b, ⟪y t, gp t⟫_ℝ + ⟪y t, g t - gp t⟫_ℝ| := by
    rw [heq]
    exact hcharge
  exact ⟨hgp, fun t => ⟨W.starProjection_apply_mem _, W.norm_starProjection_apply_le _⟩,
    interval_work_sum_split (hp.intervalIntegrable_of_Icc hab) (hc.intervalIntegrable_of_Icc hab) hwork⟩

end NavierStokes
