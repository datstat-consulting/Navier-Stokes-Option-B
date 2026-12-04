import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Order.Compact

open Set
open scoped Topology

namespace NavierStokes

/-- A compact frequency envelope that avoids zero lies in a radial
    annulus with a positive inner radius and finite outer radius. -/
theorem exists_frequency_annulus_of_isCompact {V : Type*} [NormedAddCommGroup V] {J : Set V} (hJ : IsCompact J)
    (hzero : (0 : V) ∉ J) :
    ∃ low high : ℝ, 0 < low ∧ low ≤ high ∧
      J ⊆ {ξ : V | low ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ high} := by
  rcases J.eq_empty_or_nonempty with he | hne
  · exact ⟨1, 1, zero_lt_one, le_rfl, by rw [he]; exact empty_subset _⟩
  have hn : ContinuousOn (fun x : V => ‖x‖) J := continuous_norm.continuousOn
  obtain ⟨x, hx, hmin⟩ := hJ.exists_isMinOn hne hn
  obtain ⟨y, hy, hmax⟩ := hJ.exists_isMaxOn hne hn
  have hmin' := isMinOn_iff.mp hmin
  have hmax' := isMaxOn_iff.mp hmax
  have hx0 : x ≠ 0 := fun h => hzero (h ▸ hx)
  exact ⟨‖x‖, ‖y‖, norm_pos_iff.mpr hx0, hmin' y hy,
    fun z hz => ⟨hmin' z hz, hmax' z hz⟩⟩

end NavierStokes
