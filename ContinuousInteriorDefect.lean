import ContinuousBoundedWorkPoint

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- Positive continuous work forces a quantitative state defect at a
    strictly interior time, with a fixed factor-two loss. -/
theorem continuous_boundedWork_forces_interior_state_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b δ Z : ℝ} (hab : a < b) (hδ : 0 < δ) (hZ : 0 < Z)
    (u : ℝ → H) (work : ℝ → ℝ) (hu : ContinuousOn u (Icc a b))
    (hwork : ContinuousOn work (Icc a b))
    (hpointwise : ∀ t ∈ Icc a b, |work t| ≤ Z * ‖u t‖)
    (hcharge : δ ≤ |∫ t in a..b, work t|) :
    ∃ t ∈ Ioo a b, (δ / (Z * (b - a))) / 2 < ‖u t‖ := by
  obtain ⟨t₀, ht₀, hsize⟩ :=
    continuous_boundedWork_forces_state_norm hab hZ u work hu hwork hpointwise hcharge
  have htime : 0 < b - a := sub_pos.mpr hab
  have hthreshold : 0 < δ / (Z * (b - a)) := by positivity
  have hstrict : (δ / (Z * (b - a))) / 2 < ‖u t₀‖ := by linarith
  have hnearWithin : ∀ᶠ t in 𝓝[Icc a b] t₀, (δ / (Z * (b - a))) / 2 < ‖u t‖ :=
    (hu.norm t₀ ht₀).preimage_mem_nhdsWithin (Ioi_mem_nhds hstrict)
  have hnear := eventually_nhdsWithin_iff.mp hnearWithin
  have hclosure : t₀ ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ht₀
  obtain ⟨t, htnear, ht⟩ := (mem_closure_iff_nhds.mp hclosure)
    {t | t ∈ Icc a b → (δ / (Z * (b - a))) / 2 < ‖u t‖} hnear
  exact ⟨t, ht, htnear ⟨ht.1.le, ht.2.le⟩⟩

end NavierStokes
