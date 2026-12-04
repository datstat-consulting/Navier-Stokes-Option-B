import RootRelativeParabolicTestPullback
import AffineFrameDeterminant

/-!
# Admissibility of tests transported between relative parabolic charts

The spatial derivative of the transported test is conjugated by the frame,
with one inverse dilation factor. The forward spacetime map carries the
support of the original test to a compact set containing the new support.
-/

open Set
open scoped ContDiff

namespace NavierStokes

/-- Ordinary spatial divergence gains one inverse dilation factor under the
    contravariant test transport. -/
theorem spatialDivergence_relativeParabolicSpatialTest
    (q : ℝ) (E : Space ≃L[ℝ] Space) (d : Space) {φ : Space → Space}
    (hφ : Differentiable ℝ φ) (y : Space) :
    spatialDivergence (relativeParabolicSpatialTest q E d φ) y =
      q⁻¹ * spatialDivergence φ (q⁻¹ • E.symm (y - d)) := by
  let A := E.toContinuousLinearMap
  let B := E.symm.toContinuousLinearMap
  let g (z : Space) := q⁻¹ • E.symm (z - d)
  let D := fderiv ℝ φ (g y)
  have hg : HasFDerivAt g (q⁻¹ • B) y :=
    (B.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const d)).const_smul q⁻¹
  have hder : HasFDerivAt (relativeParabolicSpatialTest q E d φ) (A.comp (D.comp (q⁻¹ • B))) y :=
    A.hasFDerivAt.comp y ((hφ (g y)).hasFDerivAt.comp y hg)
  have htest : Differentiable ℝ (relativeParabolicSpatialTest q E d φ) :=
    A.differentiable.comp (hφ.comp ((B.differentiable.comp (differentiable_id.sub_const d)).const_smul q⁻¹))
  have hBA : spatialFrameMatrix B * spatialFrameMatrix A = 1 := by
    have h : B.comp A = 1 := ContinuousLinearMap.ext fun x => E.symm_apply_apply x
    rw [← spatialFrameMatrix_comp, h, spatialFrameMatrix_one]
  have htrace : Matrix.trace (spatialFrameMatrix A * (spatialFrameMatrix D * spatialFrameMatrix B)) =
      Matrix.trace (spatialFrameMatrix D) := by
    calc
      _ = Matrix.trace ((spatialFrameMatrix D * spatialFrameMatrix B) * spatialFrameMatrix A) :=
        Matrix.trace_mul_comm _ _
      _ = _ := by rw [mul_assoc, hBA, mul_one]
  rw [← trace_spatialFrameMatrix_fderiv htest y, hder.fderiv,
    spatialFrameMatrix_comp, spatialFrameMatrix_comp, spatialFrameMatrix_smul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, htrace]
  exact congrArg (fun z : ℝ => q⁻¹ * z) (trace_spatialFrameMatrix_fderiv hφ (g y))

theorem spatialDivergence_relativeParabolicDualTest
    (q origin : ℝ) (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) {φ : Velocity}
    (hφ : ∀ t, Differentiable ℝ (fun x => φ (x, t))) (y : Space) (s : ℝ) :
    let t := inverseRelativeParabolicClock q origin s
    spatialDivergence (fun z => relativeParabolicDualTest q origin E d φ (z, s)) y =
      q⁻¹ * spatialDivergence (fun x => φ (x, t)) (q⁻¹ • (E t).symm (y - d t)) := by
  intro t
  change spatialDivergence (relativeParabolicSpatialTest q (E t) (d t) (fun x => φ (x, t))) y = _
  exact spatialDivergence_relativeParabolicSpatialTest q (E t) (d t) (hφ t) y

/-- Smoothness of the root test and coordinate paths yields a smooth test on
    the child spacetime. -/
theorem contDiff_relativeParabolicDualTest
    (q origin : ℝ) {E : ℝ → Space ≃L[ℝ] Space} {d : ℝ → Space} {φ : Velocity}
    (hE : ContDiff ℝ ∞ (fun t => (E t).toContinuousLinearMap))
    (hEinv : ContDiff ℝ ∞ (fun t => (E t).symm.toContinuousLinearMap))
    (hd : ContDiff ℝ ∞ d) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (relativeParabolicDualTest q origin E d φ) := by
  let τ (z : Spacetime) := inverseRelativeParabolicClock q origin z.2
  have hτ : ContDiff ℝ ∞ τ :=
    (contDiff_const.mul contDiff_snd).add contDiff_const
  have hx : ContDiff ℝ ∞ (fun z : Spacetime => q⁻¹ • (E (τ z)).symm (z.1 - d (τ z))) :=
    ((hEinv.comp hτ).clm_apply (contDiff_fst.sub (hd.comp hτ))).const_smul q⁻¹
  exact (hE.comp hτ).clm_apply (hφ.comp (hx.prodMk hτ))

/-- The forward chart map sends the root test support to child coordinates. -/
noncomputable def relativeParabolicTestForward
    (q origin : ℝ) (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) (z : Spacetime) :
    Spacetime :=
  (q • E z.2 z.1 + d z.2, q ^ 2 * (z.2 - origin))

theorem continuous_relativeParabolicTestForward
    (q origin : ℝ) {E : ℝ → Space ≃L[ℝ] Space} {d : ℝ → Space}
    (hE : Continuous (fun t => (E t).toContinuousLinearMap)) (hd : Continuous d) :
    Continuous (relativeParabolicTestForward q origin E d) :=
  ((((hE.comp continuous_snd).clm_apply continuous_fst).const_smul q).add
    (hd.comp continuous_snd)).prodMk (continuous_const.mul (continuous_snd.sub continuous_const))

/-- The support is contained in the exact forward image of the old support. -/
theorem tsupport_relativeParabolicDualTest_subset_image
    {q : ℝ} (hq : q ≠ 0) (origin : ℝ)
    {E : ℝ → Space ≃L[ℝ] Space} {d : ℝ → Space} {φ : Velocity}
    (hE : Continuous (fun t => (E t).toContinuousLinearMap)) (hd : Continuous d)
    (hφ : HasCompactSupport φ) :
    tsupport (relativeParabolicDualTest q origin E d φ) ⊆
      relativeParabolicTestForward q origin E d '' tsupport φ := by
  let G := relativeParabolicTestForward q origin E d
  let τ (z : Spacetime) := inverseRelativeParabolicClock q origin z.2
  let F (z : Spacetime) := (q⁻¹ • (E (τ z)).symm (z.1 - d (τ z)), τ z)
  have hright (z : Spacetime) : G (F z) = z := by
    apply Prod.ext
    · change q • E (τ z) (q⁻¹ • (E (τ z)).symm (z.1 - d (τ z))) + d (τ z) = z.1
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hq,
        one_smul, sub_add_cancel]
    · change q ^ 2 * (inverseRelativeParabolicClock q origin z.2 - origin) = z.2
      rw [inverseRelativeParabolicClock, add_sub_cancel_right, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hq), one_mul]
  refine closure_minimal (fun z hz => ⟨F z, ?_, hright z⟩)
    (hφ.image (continuous_relativeParabolicTestForward q origin hE hd)).isClosed
  apply subset_closure
  show φ (F z) ≠ 0
  intro hzero
  apply hz
  change E (τ z) (φ (F z)) = 0
  rw [hzero, map_zero]

theorem hasCompactSupport_relativeParabolicDualTest
    {q : ℝ} (hq : q ≠ 0) (origin : ℝ)
    {E : ℝ → Space ≃L[ℝ] Space} {d : ℝ → Space} {φ : Velocity}
    (hE : Continuous (fun t => (E t).toContinuousLinearMap)) (hd : Continuous d)
    (hφ : HasCompactSupport φ) :
    HasCompactSupport (relativeParabolicDualTest q origin E d φ) :=
  (hφ.image (continuous_relativeParabolicTestForward q origin hE hd)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_relativeParabolicDualTest_subset_image hq origin hE hd hφ)

/-- A test supported strictly inside a root time interval stays strictly
    inside the corresponding child time interval. -/
theorem tsupport_relativeParabolicDualTest_subset_timeStrip
    {q : ℝ} (hq : q ≠ 0) (origin : ℝ) {a b : ℝ}
    {E : ℝ → Space ≃L[ℝ] Space} {d : ℝ → Space} {φ : Velocity}
    (hE : Continuous (fun t => (E t).toContinuousLinearMap)) (hd : Continuous d)
    (hφ : HasCompactSupport φ) (hφs : tsupport φ ⊆ univ ×ˢ Ioo a b) :
    tsupport (relativeParabolicDualTest q origin E d φ) ⊆
      univ ×ˢ Ioo (q ^ 2 * (a - origin)) (q ^ 2 * (b - origin)) := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := tsupport_relativeParabolicDualTest_subset_image hq origin hE hd hφ hz
  have ht := (hφs hw).2
  have hq₂ : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  exact ⟨mem_univ _,
    mul_lt_mul_of_pos_left (sub_lt_sub_right ht.1 origin) hq₂,
    mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 origin) hq₂⟩

theorem relativeParabolicDualTest_admissible
    {q : ℝ} (hq : q ≠ 0) (origin : ℝ)
    {E : ℝ → Space ≃L[ℝ] Space} {d : ℝ → Space} {φ : Velocity}
    (hE : ContDiff ℝ ∞ (fun t => (E t).toContinuousLinearMap))
    (hEinv : ContDiff ℝ ∞ (fun t => (E t).symm.toContinuousLinearMap))
    (hd : ContDiff ℝ ∞ d) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hdiv : ∀ t y, spatialDivergence (fun x => φ (x, t)) y = 0) :
    ContDiff ℝ ∞ (relativeParabolicDualTest q origin E d φ) ∧
      HasCompactSupport (relativeParabolicDualTest q origin E d φ) ∧
      ∀ s y, spatialDivergence (fun z => relativeParabolicDualTest q origin E d φ (z, s)) y = 0 := by
  refine ⟨contDiff_relativeParabolicDualTest q origin hE hEinv hd hφ,
    hasCompactSupport_relativeParabolicDualTest hq origin hE.continuous hd.continuous hφc, ?_⟩
  intro s y
  have hslices (t : ℝ) : Differentiable ℝ (fun x => φ (x, t)) :=
    (hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  rw [spatialDivergence_relativeParabolicDualTest q origin E d hslices y s, hdiv, mul_zero]

end NavierStokes
