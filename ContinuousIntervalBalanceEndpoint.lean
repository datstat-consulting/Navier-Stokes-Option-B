import ContinuousResidualFirstHit

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Two continuous interval functions equal in the interior agree at the
    left endpoint of a nondegenerate interval. -/
theorem continuousOn_eq_left_of_Ioo {a b : ℝ} (hab : a < b)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ x ∈ Ioo a b, f x = g x) : f a = g a := by
  let clip (x : ℝ) := max a (min x b)
  have hc : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have hmap : MapsTo clip univ (Icc a b) := by
    intro x hx
    exact ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have hfc : Continuous (fun x => f (clip x)) := by
    simpa only [continuousOn_univ, Function.comp_def] using hf.comp hc.continuousOn hmap
  have hgc : Continuous (fun x => g (clip x)) := by
    simpa only [continuousOn_univ, Function.comp_def] using hg.comp hc.continuousOn hmap
  have hclosed : IsClosed {x : ℝ | f (clip x) = g (clip x)} := isClosed_eq hfc hgc
  have hsub : Ioo a b ⊆ {x : ℝ | f (clip x) = g (clip x)} := by
    intro x hx
    have hclip : clip x = x := by
      dsimp only [clip]
      rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
    simpa only [mem_setOf_eq, hclip] using hfg x hx
  have ha : a ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  have h := closure_minimal hsub hclosed ha
  simpa only [mem_setOf_eq, clip, min_eq_left hab.le, max_self] using h

/-- A scalar balance with continuous endpoint and integrand extends from
    interior lower limits to the fixed left collar. -/
theorem continuous_intervalBalance_at_left {a b : ℝ} (hab : a < b)
    (pair work : ℝ → ℝ) (hp : ContinuousOn pair (Icc a b))
    (hw : ContinuousOn work (Icc a b))
    (hbal : ∀ r ∈ Ioo a b, pair b - pair r = ∫ t in r..b, work t) :
    pair b - pair a = ∫ t in a..b, work t := by
  have hi : IntervalIntegrable work volume a b := hw.intervalIntegrable_of_Icc hab.le
  have hprim := intervalIntegral.continuousOn_primitive_interval' hi (right_mem_uIcc : b ∈ uIcc a b)
  have hwork : ContinuousOn (fun r => ∫ t in r..b, work t) (Icc a b) := by
    simpa only [uIcc_of_le hab.le, intervalIntegral.integral_symm (a := b) (b := _), neg_neg] using hprim.neg
  exact continuousOn_eq_left_of_Ioo hab (fun r => pair b - pair r)
    (fun r => ∫ t in r..b, work t) (continuousOn_const.sub hp) hwork hbal

end NavierStokes
