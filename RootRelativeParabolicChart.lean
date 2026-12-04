import ParabolicAffineMomentum
import Mathlib.LinearAlgebra.Determinant

/-!
# Change between normalized root charts

The root and child coordinates refer to the same physical point. The
relative frame therefore acts on velocity by its transpose, with one
factor of the relative scale. A physical source also acquires the
relative clock factor.
-/

namespace NavierStokes

/-- Child-normalized time for a point on the root-normalized clock. -/
noncomputable def relativeParabolicTime (rootScale childScale rootOrigin childOrigin t : ℝ) : ℝ :=
  normalizedTime childScale childOrigin (physicalTime rootScale rootOrigin t)

theorem relativeParabolicTime_eq (rootScale childScale : ℝˣ) (rootOrigin childOrigin t : ℝ) :
    relativeParabolicTime rootScale childScale rootOrigin childOrigin t =
      ((childScale : ℝ) / (rootScale : ℝ)) ^ 2 *
        (t - normalizedTime rootScale rootOrigin childOrigin) := by
  unfold relativeParabolicTime normalizedTime physicalTime
  field_simp [rootScale.ne_zero]
  ring

/-- The determinant-one frame part, before applying the relative dilation. -/
noncomputable def relativeParabolicFrame (rootFrame childFrame : Space ≃L[ℝ] Space) :
    Space ≃L[ℝ] Space :=
  rootFrame.trans childFrame.symm

theorem det_relativeParabolicFrame (rootFrame childFrame : Space ≃L[ℝ] Space)
    (hroot : LinearMap.det rootFrame.toLinearEquiv.toLinearMap = 1)
    (hchild : LinearMap.det childFrame.toLinearEquiv.toLinearMap = 1) :
    LinearMap.det (relativeParabolicFrame rootFrame childFrame).toLinearEquiv.toLinearMap = 1 := by
  let C := childFrame.toLinearEquiv.toLinearMap
  let Cinv := childFrame.symm.toLinearEquiv.toLinearMap
  have hidentity : C.comp Cinv = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact childFrame.apply_symm_apply v
  have hCinv := congrArg LinearMap.det hidentity
  change LinearMap.det C = 1 at hchild
  rw [LinearMap.det_comp, hchild, one_mul, LinearMap.det_id] at hCinv
  change LinearMap.det (Cinv.comp rootFrame.toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp, hCinv, hroot, one_mul]

theorem norm_relativeParabolicFrame_le (rootFrame childFrame : Space ≃L[ℝ] Space) :
    ‖(relativeParabolicFrame rootFrame childFrame).toContinuousLinearMap‖ ≤
      ‖childFrame.symm.toContinuousLinearMap‖ * ‖rootFrame.toContinuousLinearMap‖ ∧
    ‖(relativeParabolicFrame rootFrame childFrame).symm.toContinuousLinearMap‖ ≤
      ‖rootFrame.symm.toContinuousLinearMap‖ * ‖childFrame.toContinuousLinearMap‖ := by
  constructor
  · change ‖childFrame.symm.toContinuousLinearMap.comp rootFrame.toContinuousLinearMap‖ ≤ _
    exact childFrame.symm.toContinuousLinearMap.opNorm_comp_le rootFrame.toContinuousLinearMap
  · change ‖rootFrame.symm.toContinuousLinearMap.comp childFrame.toContinuousLinearMap‖ ≤ _
    exact rootFrame.symm.toContinuousLinearMap.opNorm_comp_le childFrame.toContinuousLinearMap

/-- Coordinates of a root point in the child chart, including spatial and
    temporal offsets. -/
noncomputable def relativeParabolicSpacetime (rootScale childScale : ℝˣ)
    (rootOrigin childOrigin : ℝ) (rootCenter childCenter : ℝ → Space)
    (rootFrame childFrame : ℝ → Space ≃L[ℝ] Space) (z : Spacetime) : Spacetime :=
  let σ := relativeParabolicTime rootScale childScale rootOrigin childOrigin z.2
  let E := relativeParabolicFrame (rootFrame z.2) (childFrame σ)
  (((childScale : ℝ) / (rootScale : ℝ)) • E z.1 +
    (childScale : ℝ) • (childFrame σ).symm (rootCenter z.2 - childCenter σ), σ)

theorem affineSpacetime_relativeParabolicSpacetime (rootScale childScale : ℝˣ)
    (rootOrigin childOrigin : ℝ) (rootCenter childCenter : ℝ → Space)
    (rootFrame childFrame : ℝ → Space ≃L[ℝ] Space) (z : Spacetime) :
    affineSpacetime (physicalTime childScale childOrigin) childCenter (parabolicFrame (fun _ => childScale) childFrame)
      (relativeParabolicSpacetime rootScale childScale rootOrigin childOrigin rootCenter childCenter
        rootFrame childFrame z) =
    affineSpacetime (physicalTime rootScale rootOrigin) rootCenter (parabolicFrame (fun _ => rootScale) rootFrame) z := by
  let σ := relativeParabolicTime rootScale childScale rootOrigin childOrigin z.2
  let q := (childScale : ℝ) / (rootScale : ℝ)
  let E := relativeParabolicFrame (rootFrame z.2) (childFrame σ)
  apply Prod.ext
  · simp only [affineSpacetime, relativeParabolicSpacetime, parabolicFrame_apply]
    change (childScale : ℝ)⁻¹ • childFrame σ
      (q • E z.1 + (childScale : ℝ) • (childFrame σ).symm (rootCenter z.2 - childCenter σ)) +
        childCenter σ = (rootScale : ℝ)⁻¹ • rootFrame z.2 z.1 + rootCenter z.2
    have hx : childFrame σ (E z.1) = rootFrame z.2 z.1 :=
      (childFrame σ).apply_symm_apply _
    have hq : (childScale : ℝ)⁻¹ * q = (rootScale : ℝ)⁻¹ := by
      dsimp only [q]
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ childScale.ne_zero, one_mul]
    simp only [map_add, map_smul, hx, ContinuousLinearEquiv.apply_symm_apply, smul_add,
      smul_smul, hq, inv_mul_cancel₀ childScale.ne_zero, one_smul]
    abel
  · exact physicalTime_normalizedTime childScale.ne_zero childOrigin _

/-- The exact velocity in the root chart is the child velocity at the
    relative point, pulled back as a covector and dilated once. -/
theorem affineOneForm_relativeParabolicSpacetime (rootScale childScale : ℝˣ)
    (rootOrigin childOrigin : ℝ) (rootCenter childCenter : ℝ → Space)
    (rootFrame childFrame : ℝ → Space ≃L[ℝ] Space) (v : Velocity) (z : Spacetime) :
    let r := relativeParabolicSpacetime rootScale childScale rootOrigin childOrigin rootCenter childCenter
      rootFrame childFrame z
    let E := relativeParabolicFrame (rootFrame z.2) (childFrame r.2)
    affineOneForm (physicalTime rootScale rootOrigin) rootCenter
      (parabolicFrame (fun _ => rootScale) rootFrame) v z =
      ((childScale : ℝ) / (rootScale : ℝ)) • spatialTranspose E.toContinuousLinearMap
        (affineOneForm (physicalTime childScale childOrigin) childCenter
          (parabolicFrame (fun _ => childScale) childFrame) v r) := by
  intro r E
  have hpos :=
    affineSpacetime_relativeParabolicSpacetime rootScale childScale rootOrigin childOrigin rootCenter childCenter
      rootFrame childFrame z
  change affineSpacetime (physicalTime childScale childOrigin) childCenter
    (parabolicFrame (fun _ => childScale) childFrame) r = _ at hpos
  have hFrame : (rootFrame z.2).toContinuousLinearMap =
      (childFrame r.2).toContinuousLinearMap.comp E.toContinuousLinearMap := by
    ext y i
    exact (congrFun ((childFrame r.2).apply_symm_apply (rootFrame z.2 y)) i).symm
  have hq : ((childScale : ℝ) / (rootScale : ℝ)) * (childScale : ℝ)⁻¹ =
      (rootScale : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ childScale.ne_zero, one_mul]
  unfold affineOneForm
  rw [hpos, parabolicFrame_toCLM, parabolicFrame_toCLM, map_smul, map_smul,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, smul_smul, hq,
    hFrame, spatialTranspose_comp, ContinuousLinearMap.comp_apply]

/-- The same change of chart on a normalized physical force carries a
    cubic scale factor, including the two powers from the clock. -/
theorem affineForce_relativeParabolicSpacetime (rootScale childScale : ℝˣ)
    (rootOrigin childOrigin : ℝ) (rootCenter childCenter : ℝ → Space)
    (rootFrame childFrame : ℝ → Space ≃L[ℝ] Space) (f : Velocity) (z : Spacetime) :
    let r := relativeParabolicSpacetime rootScale childScale rootOrigin childOrigin rootCenter childCenter
      rootFrame childFrame z
    let E := relativeParabolicFrame (rootFrame z.2) (childFrame r.2)
    (rootScale : ℝ)⁻¹ ^ 2 • affineOneForm (physicalTime rootScale rootOrigin) rootCenter
      (parabolicFrame (fun _ => rootScale) rootFrame) f z =
      ((childScale : ℝ) / (rootScale : ℝ)) ^ 3 • spatialTranspose E.toContinuousLinearMap
        ((childScale : ℝ)⁻¹ ^ 2 • affineOneForm (physicalTime childScale childOrigin) childCenter
          (parabolicFrame (fun _ => childScale) childFrame) f r) := by
  intro r E
  have hrel :=
    affineOneForm_relativeParabolicSpacetime rootScale childScale rootOrigin childOrigin rootCenter childCenter
      rootFrame childFrame f z
  dsimp only at hrel
  change _ =
    ((childScale : ℝ) / (rootScale : ℝ)) • spatialTranspose E.toContinuousLinearMap
      (affineOneForm (physicalTime childScale childOrigin) childCenter
        (parabolicFrame (fun _ => childScale) childFrame) f r) at hrel
  rw [hrel, map_smul, smul_smul, smul_smul]
  congr 1
  field_simp [rootScale.ne_zero, childScale.ne_zero]

end NavierStokes
