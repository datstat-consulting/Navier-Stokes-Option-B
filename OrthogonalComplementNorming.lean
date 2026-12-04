import HilbertFixedChargedNormingPacket
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace

namespace NavierStokes

/-- A positive orthogonal-complement norm yields a unit packet in that
    complement with the same lower pairing threshold. -/
theorem exists_orthogonalComplement_norming_packet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Q : H →L[ℝ] H) (hself : Q.adjoint = Q) (hidemp : ∀ x, Q (Q x) = Q x)
    (x : H) {δ : ℝ} (hδ : 0 < δ) (hcharge : δ ≤ ‖x - Q x‖) :
    ∃ φ : H, ‖φ‖ = 1 ∧ Q φ = 0 ∧ δ ≤ ⟪x, φ⟫_ℝ := by
  let z := x - Q x
  have hzpos : 0 < ‖z‖ := hδ.trans_le hcharge
  have hQz : Q z = 0 := by
    dsimp only [z]
    rw [map_sub, hidemp, sub_self]
  have horth : ⟪Q x, z⟫_ℝ = 0 := by
    have h := ContinuousLinearMap.adjoint_inner_right Q x z
    rw [hself, hQz, inner_zero_right] at h
    exact h.symm
  have hpair : ⟪x, z⟫_ℝ = ‖z‖ ^ 2 := by
    calc
      ⟪x, z⟫_ℝ = ⟪Q x + z, z⟫_ℝ := by congr 1 <;> dsimp only [z] <;> abel
      _ = ‖z‖ ^ 2 := by rw [inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq]
  let φ := ‖z‖⁻¹ • z
  have hφnorm : ‖φ‖ = 1 := by
    dsimp only [φ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
  have hφzero : Q φ = 0 := by dsimp only [φ]; rw [map_smul, hQz, smul_zero]
  have hφpair : ⟪x, φ⟫_ℝ = ‖z‖ := by
    dsimp only [φ]
    rw [real_inner_smul_right, hpair]
    field_simp
  exact ⟨φ, hφnorm, hφzero, hφpair ▸ hcharge⟩

end NavierStokes
