import HilbertChargedNormingPacket

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A charged transposed detector has either an endpoint charge or one
    of the two explicitly retained source and leakage charges. -/
theorem charged_transposition_endpoint_or_two_works
    {δ Q leak source : ℝ} (hcharge : δ ≤ |Q|) (x z : E)
    (hidentity : Q = ⟪x, z⟫_ℝ + leak + source) :
    δ / 2 ≤ |⟪x, z⟫_ℝ| ∨ δ / 4 ≤ |leak| ∨ δ / 4 ≤ |source| := by
  have hfirst := abs_add_le ⟪x, z⟫_ℝ (leak + source)
  have hsecond := abs_add_le leak source
  rw [show ⟪x, z⟫_ℝ + leak + source = ⟪x, z⟫_ℝ + (leak + source) by ring] at hidentity
  rw [hidentity] at hcharge
  by_cases hend : δ / 2 ≤ |⟪x, z⟫_ℝ|
  · exact Or.inl hend
  · right
    by_cases hleak : δ / 4 ≤ |leak|
    · exact Or.inl hleak
    · right
      have hend' : |⟪x, z⟫_ℝ| < δ / 2 := lt_of_not_ge hend
      have hleak' : |leak| < δ / 4 := lt_of_not_ge hleak
      linarith only [hcharge, hfirst, hsecond, hend', hleak']

/-- If the forced adjoint endpoint is uniformly bounded, the endpoint
    alternative yields a unit packet with a quantitative pairing. -/
theorem charged_transposition_packet_or_two_works
    {δ Q leak source C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hcharge : δ ≤ |Q|) (x z : E) (hz : ‖z‖ ≤ C)
    (hidentity : Q = ⟪x, z⟫_ℝ + leak + source) :
    (∃ φ : E, ‖φ‖ = 1 ∧ δ / (2 * C) ≤ |⟪x, φ⟫_ℝ|) ∨
      δ / 4 ≤ |leak| ∨ δ / 4 ≤ |source| := by
  rcases charged_transposition_endpoint_or_two_works hcharge x z hidentity with hend | hleak | hsource
  · left
    obtain ⟨φ, hφ, hp⟩ := exists_unit_packet_of_charged_pairing (show 0 < δ / 2 by positivity)
      hC x z hz hend
    exact ⟨φ, hφ, by simpa only [div_div] using hp⟩
  · exact Or.inr (Or.inl hleak)
  · exact Or.inr (Or.inr hsource)

end NavierStokes
