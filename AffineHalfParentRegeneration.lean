import DiffuseRegeneration

open Set

namespace NavierStokes

/-- The invariant charge floor and window remain available when the
    detector pairing retains half of the usual parent-size bound. -/
theorem exists_halfParent_regeneration_bounds {C decay frontier dInitial SInitial : ℝ}
    (hC : 0 < C) (hdecay : 0 < decay) (hfrontier : 0 < frontier)
    (hdInitial : 0 < dInitial) (hSInitial : 0 ≤ SInitial) :
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
      ∀ d S amplitude, dMin ≤ d → 0 < S → S ≤ SMax →
        Real.sqrt (d / (4 * C * S)) / 2 ≤ amplitude →
        0 < amplitude ∧ 2 * dMin ≤ amplitude / 8 ∧
          max 0 (Real.log (frontier / amplitude)) / decay ≤ SMax := by
  obtain ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, hregenerate⟩ :=
    exists_diffuse_parent_regeneration_bounds (Cstar := 4 * C)
      (by positivity) hdecay hfrontier hdInitial hSInitial
  refine ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, ?_⟩
  intro d S amplitude hd hS hSle hA
  have hdpos : 0 < d := hdMin.1.trans_le hd
  have hroot : Real.sqrt (d / (4 * (4 * C) * S)) =
      Real.sqrt (d / (4 * C * S)) / 2 := by
    rw [show d / (4 * (4 * C) * S) = (d / (4 * C * S)) / 4 by
      field_simp [hC.ne', hS.ne'],
      Real.sqrt_div (by positivity : 0 ≤ d / (4 * C * S)), show Real.sqrt 4 = 2 by norm_num]
  exact hregenerate d S amplitude hd hS hSle (hroot.le.trans hA)

end NavierStokes
