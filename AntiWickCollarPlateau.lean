import AntiWick

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

/-- The manuscript's expanding phase-space mask equals one on the
    corresponding position ball and frequency annulus. -/
theorem expandingAntiWickMask_eq_one_of_collar
    {E : Type*} [NormedAddCommGroup E] (m : ℕ) (z : E × E)
    (hx : ‖z.1‖ ≤ antiWickMaskRadius m)
    (hlo : (antiWickMaskRadius m)⁻¹ ≤ ‖z.2‖)
    (hhi : ‖z.2‖ ≤ antiWickMaskRadius m) :
    expandingAntiWickMask m z = 1 := by
  classical
  have hR : 0 < antiWickMaskRadius m := pow_pos (by norm_num) _
  have hzpos : 0 < ‖z.2‖ := (inv_pos.mpr hR).trans_le hlo
  have hz : z.2 ≠ 0 := norm_pos_iff.mp hzpos
  have h₁ : Real.smoothTransition (2 - ‖z.1‖ / antiWickMaskRadius m) = 1 :=
    Real.smoothTransition.one_of_one_le (by have := (div_le_one hR).mpr hx; linarith)
  have h₂ : Real.smoothTransition (2 - ‖z.2‖ / antiWickMaskRadius m) = 1 :=
    Real.smoothTransition.one_of_one_le (by have := (div_le_one hR).mpr hhi; linarith)
  have h₃ : Real.smoothTransition (2 - (antiWickMaskRadius m)⁻¹ / ‖z.2‖) = 1 :=
    Real.smoothTransition.one_of_one_le (by have := (div_le_one hzpos).mpr hlo; linarith)
  change (if z.2 = 0 then 0 else
    Real.smoothTransition (2 - ‖z.1‖ / antiWickMaskRadius m) *
      Real.smoothTransition (2 - ‖z.2‖ / antiWickMaskRadius m) *
      Real.smoothTransition (2 - (antiWickMaskRadius m)⁻¹ / ‖z.2‖)) = 1
  simp only [if_neg hz, h₁, h₂, h₃, mul_one]

end NavierStokes

