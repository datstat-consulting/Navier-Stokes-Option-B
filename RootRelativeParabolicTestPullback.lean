import RootRelativeParabolicChart
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set

namespace NavierStokes

private theorem dotVelocity_scaled_left (q : ℝ) (v w : Space) :
    dotVelocity (q • v) w = q * dotVelocity v w := by
  simp only [dotVelocity, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- A root test written in child spatial coordinates. The frame acts on
    the test in the opposite slot from the covector force. -/
noncomputable def relativeParabolicSpatialTest (q : ℝ) (E : Space ≃L[ℝ] Space)
    (d : Space) (φ : Space → Space) (y : Space) : Space :=
  E (φ (q⁻¹ • E.symm (y - d)))

theorem relativeParabolicSpatialTest_at_pullback (q : ℝ) (hq : 0 < q)
    (E : Space ≃L[ℝ] Space) (d : Space) (φ : Space → Space) (x : Space) :
    relativeParabolicSpatialTest q E d φ (q • E x + d) = E (φ x) := by
  rw [relativeParabolicSpatialTest, add_sub_cancel_right, map_smul E.symm,
    E.symm_apply_apply, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]

/-- The cubic force factor is exactly canceled by the spatial Jacobian
    in the tested equation. -/
theorem integral_relativeParabolicForcePairing_space
    (q : ℝ) (hq : 0 < q) (E : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det E.toLinearEquiv.toLinearMap = 1) (d : Space)
    (f φ : Space → Space) :
    (∫ x : Space, dotVelocity (q ^ 3 • spatialTranspose E.toContinuousLinearMap (f (q • E x + d))) (φ x)) =
      ∫ y : Space, dotVelocity (f y) (relativeParabolicSpatialTest q E d φ y) := by
  let g (y : Space) := dotVelocity (f y) (relativeParabolicSpatialTest q E d φ y)
  let h (x : Space) := g (E x + d)
  have hE : MeasurePreserving E (volume : Measure Space) volume := by
    refine ⟨E.continuous.measurable, ?_⟩
    have hmap := (volume : Measure Space).map_linearMap_addHaar_eq_smul_addHaar (hdet.trans_ne one_ne_zero)
    simpa [hdet] using hmap
  have hfin : Module.finrank ℝ Space = 3 := by simp [Space]
  have htranslate : (∫ x : Space, h x) = ∫ y : Space, g y := by
    calc
      _ = ∫ x : Space, g (x + d) := hE.integral_comp E.toHomeomorph.measurableEmbedding (fun x => g (x + d))
      _ = _ := integral_add_right_eq_self g d
  calc
    _ = ∫ x : Space, q ^ 3 * h (q • x) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change dotVelocity (q ^ 3 • spatialTranspose E.toContinuousLinearMap (f (q • E x + d)))
        (φ x) = q ^ 3 * h (q • x)
      rw [dotVelocity_scaled_left, dotVelocity_spatialTranspose]
      dsimp only [h, g]
      rw [map_smul E, relativeParabolicSpatialTest_at_pullback q hq E d φ x]
      rfl
    _ = _ := by
      rw [integral_const_mul, (volume : Measure Space).integral_comp_smul_of_nonneg h q (hR := hq.le),
        hfin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hq.ne'), one_mul, htranslate]

/-- The root time corresponding to a child-normalized time. -/
noncomputable def inverseRelativeParabolicClock (q origin s : ℝ) : ℝ := (q ^ 2)⁻¹ * s + origin

theorem inverseRelativeParabolicClock_at_pullback (q : ℝ) (hq : q ≠ 0) (origin t : ℝ) :
    inverseRelativeParabolicClock q origin (q ^ 2 * (t - origin)) = t := by
  rw [inverseRelativeParabolicClock, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hq), one_mul,
    sub_add_cancel]

/-- The test on a child cylinder obtained from the root test by the
    inverse clock and spatial coordinate maps. -/
noncomputable def relativeParabolicDualTest (q origin : ℝ)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) (φ : Velocity) (z : Spacetime) : Space :=
  let t := inverseRelativeParabolicClock q origin z.2
  relativeParabolicSpatialTest q (E t) (d t) (fun x => φ (x, t)) z.1

/-- Exact signed force pairing on the corresponding cylinders. The
    factor `q⁻²` comes from the time change after the spatial cancellation. -/
theorem integral_relativeParabolicForcePairing
    (q : ℝ) (hq : 0 < q) (origin a b : ℝ)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space)
    (hdet : ∀ t ∈ uIcc a b, LinearMap.det (E t).toLinearEquiv.toLinearMap = 1)
    (f φ : Velocity) :
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    (∫ t in a..b, ∫ x : Space,
      dotVelocity (q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (f (q • E t x + d t, σ t))) (φ (x, t))) =
      (q ^ 2)⁻¹ * (∫ s in σ a..σ b, ∫ y : Space,
        dotVelocity (f (y, s)) (relativeParabolicDualTest q origin E d φ (y, s))) := by
  intro σ
  let J (s : ℝ) := ∫ y : Space, dotVelocity (f (y, s)) (relativeParabolicDualTest q origin E d φ (y, s))
  calc
    _ = ∫ t in a..b, J (σ t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      change (∫ x : Space,
        dotVelocity (q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (f (q • E t x + d t, σ t)))
          (φ (x, t))) = J (σ t)
      rw [integral_relativeParabolicForcePairing_space q hq (E t) (hdet t ht) (d t)
        (fun y => f (y, σ t)) (fun x => φ (x, t))]
      have hinv : inverseRelativeParabolicClock q origin (σ t) = t :=
        inverseRelativeParabolicClock_at_pullback q hq.ne' origin t
      unfold J
      simp only [relativeParabolicDualTest, hinv]
    _ = _ := by
      have hclock : σ = fun t => q ^ 2 * t + (-(q ^ 2 * origin)) := by
        funext t
        dsimp only [σ]
        ring
      rw [hclock, intervalIntegral.integral_comp_mul_add (c := q ^ 2) J (pow_ne_zero 2 hq.ne')]
      rfl

end NavierStokes
