import ScalarTranspositionAlternative
import HilbertFixedChargedNormingPacket

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The endpoint packet remains in the same invariant channel as the
    forced adjoint, while leakage and source work remain separate exits. -/
theorem charged_transposition_fixedPacket_or_two_works
    {δ Qwork leak source C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hcharge : δ ≤ |Qwork|) (P : E →L[ℝ] E) (x z : E)
    (hfixed : P z = z) (hz : ‖z‖ ≤ C)
    (hidentity : Qwork = ⟪x, z⟫_ℝ + leak + source) :
    (∃ φ : E, ‖φ‖ = 1 ∧ P φ = φ ∧ δ / (2 * C) ≤ |⟪x, φ⟫_ℝ|) ∨
      δ / 4 ≤ |leak| ∨ δ / 4 ≤ |source| := by
  rcases charged_transposition_endpoint_or_two_works hcharge x z hidentity with hend | hleak | hsource
  · left
    obtain ⟨φ, hφ, hφfixed, hp⟩ := exists_fixed_unit_packet_of_charged_pairing
      (show 0 < δ / 2 by positivity) hC P x z hfixed hz hend
    exact ⟨φ, hφ, hφfixed, by simpa only [div_div] using hp⟩
  · exact Or.inr (Or.inl hleak)
  · exact Or.inr (Or.inr hsource)

end NavierStokes
