import ContinuousInteriorDefect

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- Charged detector work forces a quantitative state defect strictly
    inside the detection window. -/
theorem continuous_detectorWork_forces_interior_state_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b δ Z : ℝ} (hab : a < b) (hδ : 0 < δ) (hZ : 0 < Z)
    (u g : ℝ → H) (hu : ContinuousOn u (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ Z)
    (hcharge : δ ≤ |∫ t in a..b, ⟪u t, g t⟫_ℝ|) :
    ∃ t ∈ Ioo a b, (δ / (Z * (b - a))) / 2 < ‖u t‖ := by
  apply continuous_boundedWork_forces_interior_state_norm hab hδ hZ u
    (fun t => ⟪u t, g t⟫_ℝ) hu (hu.inner hg) ?_ hcharge
  intro t ht
  calc
    |⟪u t, g t⟫_ℝ| ≤ ‖u t‖ * ‖g t‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u t‖ * Z := mul_le_mul_of_nonneg_left (hgnorm t ht) (norm_nonneg _)
    _ = Z * ‖u t‖ := mul_comm _ _

end NavierStokes
