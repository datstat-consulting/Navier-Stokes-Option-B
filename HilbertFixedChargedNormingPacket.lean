import HilbertChargedNormingPacket
import AnnularInhomogeneousAdjoint

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonzero bounded detector with a charged pairing gives a unit packet
    with the corresponding quantitative endpoint charge. -/
theorem exists_fixed_unit_packet_of_charged_pairing
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (Q : E →L[ℝ] E) (x z : E)
    (hfixed : Q z = z) (hz : ‖z‖ ≤ C) (hcharge : δ ≤ |⟪x, z⟫_ℝ|) :
    ∃ φ : E, ‖φ‖ = 1 ∧ Q φ = φ ∧ δ / C ≤ |⟪x, φ⟫_ℝ| := by
  have hzpos : 0 < ‖z‖ := by
    by_contra h
    have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt h) (norm_nonneg _))
    subst z
    simp only [inner_zero_right, abs_zero] at hcharge
    linarith
  let φ : E := ‖z‖⁻¹ • z
  have hφ : ‖φ‖ = 1 := by
    dsimp only [φ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
  have hpair : |⟪x, z⟫_ℝ| = ‖z‖ * |⟪x, φ⟫_ℝ| := by
    dsimp only [φ]
    rw [real_inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr hzpos.le)]
    rw [← mul_assoc, mul_inv_cancel₀ hzpos.ne', one_mul]
  refine ⟨φ, hφ, ?_, ?_⟩
  · dsimp only [φ]
    rw [map_smul, hfixed]
  · apply (div_le_iff₀ hC).2
    rw [hpair] at hcharge
    simpa only [mul_comm] using hcharge.trans (mul_le_mul_of_nonneg_right hz (abs_nonneg _))

end NavierStokes
