import AffineMatrixMetricCancellation

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

set_option synthInstance.maxHeartbeats 400000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap

/-- Complex extension preserves composition of real frame matrices. -/
theorem complexAffineOperator_comp (A B : Space →L[ℝ] Space) :
    complexAffineOperator (A.comp B) = (complexAffineOperator A).comp (complexAffineOperator B) := by
  apply ContinuousLinearMap.ext
  intro u
  have hsplit : u = complexAffineVelocity (fun j => (u j).re) +
      Complex.I • complexAffineVelocity (fun j => (u j).im) := by
    apply PiLp.ext
    intro j
    change u j = ((u j).re : ℂ) + Complex.I * ((u j).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit]
  simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, complexAffineOperator_apply_real]

/-- The logarithmic metric stretch is the complex extension of the
    one-form stretching operator in the affine momentum equation. -/
theorem affineFrame_metric_logarithmicStretch (e : Space ≃L[ℝ] Space) (e' : Space →L[ℝ] Space) :
    let D := affineFrameInverseTranspose e
    let D' := complexAffineOperator (spatialTranspose
      (-(e.symm.toContinuousLinearMap.comp (e'.comp e.symm.toContinuousLinearMap))));
    -(D.symm.toContinuousLinearMap.comp D') =
      complexAffineOperator ((spatialTranspose e').comp (spatialTranspose e.symm.toContinuousLinearMap)) := by
  intro D D'
  let C := complexAffineOperator ((spatialTranspose e').comp (spatialTranspose e.symm.toContinuousLinearMap))
  have hD' : D' = -(D.toContinuousLinearMap.comp C) := by
    change complexAffineOperator (spatialTranspose
      (-(e.symm.toContinuousLinearMap.comp (e'.comp e.symm.toContinuousLinearMap)))) =
      -((complexAffineOperator (spatialTranspose e.symm.toContinuousLinearMap)).comp
        (complexAffineOperator ((spatialTranspose e').comp (spatialTranspose e.symm.toContinuousLinearMap))))
    simp only [map_neg, spatialTranspose_comp, complexAffineOperator_comp, ContinuousLinearMap.comp_assoc]
  rw [hD']
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, map_neg, neg_neg]
  change D.symm (D (C v)) = C v
  exact D.symm_apply_apply (C v)

/-- The stretch appearing in the affine momentum equation cancels the
    derivative of its inverse-transpose metric factor on packet space. -/
theorem affineFrame_physical_stretch_cancellation (e : Space ≃L[ℝ] Space)
    (e' : Space →L[ℝ] Space) (u : Packet) :
    let D := affineFrameInverseTranspose e
    let D' := complexAffineOperator (spatialTranspose
      (-(e.symm.toContinuousLinearMap.comp (e'.comp e.symm.toContinuousLinearMap))))
    affineMatrixLpLift D' u + affineMatrixLpLift D.toContinuousLinearMap
      (affineMatrixLpLift (complexAffineOperator
        ((spatialTranspose e').comp (spatialTranspose e.symm.toContinuousLinearMap))) u) = 0 := by
  intro D D'
  have h := affineMatrix_metric_stretch_cancellation D D' u
  rw [affineFrame_metric_logarithmicStretch e e'] at h
  exact h

end NavierStokes
