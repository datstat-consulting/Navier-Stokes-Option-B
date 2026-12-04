import RootRelativeParabolicTestPullback

open MeasureTheory Set

namespace NavierStokes

theorem relativeParabolicClock_after_inverse (q : ℝ) (hq : q ≠ 0) (origin s : ℝ) :
    q ^ 2 * (inverseRelativeParabolicClock q origin s - origin) = s := by
  rw [inverseRelativeParabolicClock, add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_mul]

/-- Write a child test back on the root chart, applying the inverse
    frame to its vector value. -/
noncomputable def inverseRelativeParabolicDualTest (q origin : ℝ)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) (ψ : Velocity) (z : Spacetime) : Space :=
  (E z.2).symm (ψ (q • E z.2 z.1 + d z.2, q ^ 2 * (z.2 - origin)))

/-- Relative chart transport is invertible and linear on the test fields. -/
noncomputable def relativeParabolicDualTestEquiv (q origin : ℝ) (hq : 0 < q)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) : Velocity ≃ₗ[ℝ] Velocity where
  toFun := relativeParabolicDualTest q origin E d
  invFun := inverseRelativeParabolicDualTest q origin E d
  left_inv := by
    intro φ
    funext z
    change (E z.2).symm (relativeParabolicDualTest q origin E d φ
      (q • E z.2 z.1 + d z.2, q ^ 2 * (z.2 - origin))) = φ z
    simp only [relativeParabolicDualTest, inverseRelativeParabolicClock_at_pullback q hq.ne']
    rw [relativeParabolicSpatialTest_at_pullback q hq (E z.2) (d z.2) (fun x => φ (x, z.2)),
      ContinuousLinearEquiv.symm_apply_apply]
  right_inv := by
    intro ψ
    funext z
    let t := inverseRelativeParabolicClock q origin z.2
    let x := q⁻¹ • (E t).symm (z.1 - d t)
    have htime : q ^ 2 * (t - origin) = z.2 := relativeParabolicClock_after_inverse q hq.ne' origin z.2
    have hspace : q • E t x + d t = z.1 := by
      rw [show x = q⁻¹ • (E t).symm (z.1 - d t) from rfl, map_smul (E t),
        ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hq.ne', one_smul, sub_add_cancel]
    change E t ((E t).symm (ψ (q • E t x + d t, q ^ 2 * (t - origin)))) = ψ z
    rw [hspace, htime, ContinuousLinearEquiv.apply_symm_apply]
  map_add' := by
    intro φ ψ
    funext z
    simp only [relativeParabolicDualTest, relativeParabolicSpatialTest, Pi.add_apply, map_add]
  map_smul' := by
    intro c φ
    funext z
    simp only [relativeParabolicDualTest, relativeParabolicSpatialTest, Pi.smul_apply, map_smul, RingHom.id_apply]

/-- Any selected child test has an exact root test giving the same
    force pairing after the clock factor is removed. -/
theorem integral_relativeParabolicForcePairing_of_child_test
    (q : ℝ) (hq : 0 < q) (origin a b : ℝ)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space)
    (hdet : ∀ t ∈ uIcc a b, LinearMap.det (E t).toLinearEquiv.toLinearMap = 1) (f ψ : Velocity) :
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let φ := inverseRelativeParabolicDualTest q origin E d ψ
    (∫ t in a..b, ∫ x : Space,
      dotVelocity (q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (f (q • E t x + d t, σ t))) (φ (x, t))) =
      (q ^ 2)⁻¹ * (∫ s in σ a..σ b, ∫ y : Space, dotVelocity (f (y, s)) (ψ (y, s))) := by
  intro σ φ
  have h : relativeParabolicDualTest q origin E d φ = ψ :=
    (relativeParabolicDualTestEquiv q origin hq E d).apply_symm_apply ψ
  have hpair := integral_relativeParabolicForcePairing q hq origin a b E d hdet f φ
  dsimp only at hpair
  rw [h] at hpair
  exact hpair

end NavierStokes
