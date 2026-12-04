import AffineMatrixLpLift
import AffineMatrixInvariantSections
import AffineBesselLeray
import AffineMetricEnergy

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

theorem affineMatrixLpLift_comp_apply (M N : MatrixMap) (u : Packet) :
    affineMatrixLpLift (M.comp N) u = affineMatrixLpLift M (affineMatrixLpLift N u) := by
  exact (affinePointwiseOperatorFamily_comp M N u).symm

/-- Frame and inverse-frame bounds compare the metric factor norm with
    the ambient packet norm. -/
theorem affineMatrix_metric_norm_equivalence (D : C³ ≃L[ℂ] C³) (u : Packet) :
    ‖affineMatrixLpLift D.toContinuousLinearMap u‖ ≤ ‖D.toContinuousLinearMap‖ * ‖u‖ ∧
    ‖u‖ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖affineMatrixLpLift D.toContinuousLinearMap u‖ := by
  have hbound (M : MatrixMap) (v : Packet) : ‖affineMatrixLpLift M v‖ ≤ ‖M‖ * ‖v‖ :=
    ((M.compLpL 2 (volume : Measure V)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right M.norm_compLpL_le (norm_nonneg _))
  have hinv : affineMatrixLpLift D.symm.toContinuousLinearMap
      (affineMatrixLpLift D.toContinuousLinearMap u) = u := by
    rw [← affineMatrixLpLift_comp_apply]
    have hmat : D.symm.toContinuousLinearMap.comp D.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ C³ := by
      apply ContinuousLinearMap.ext
      intro v
      exact D.symm_apply_apply v
    rw [hmat]
    exact affinePointwiseOperatorFamily_id u
  refine ⟨hbound D.toContinuousLinearMap u, ?_⟩
  simpa only [hinv] using hbound D.symm.toContinuousLinearMap (affineMatrixLpLift D.toContinuousLinearMap u)

set_option maxHeartbeats 4000000 in
/-- For an invertible metric factor, its logarithmic stretching exactly
    cancels the derivative of the factor on every packet. -/
theorem affineMatrix_metric_stretch_cancellation (D : C³ ≃L[ℂ] C³)
    (D' : MatrixMap) (u : Packet) :
    affineMatrixLpLift D' u + affineMatrixLpLift D.toContinuousLinearMap
      (affineMatrixLpLift (-(D.symm.toContinuousLinearMap.comp D')) u) = 0 := by
  have hmatrix : D.toContinuousLinearMap.comp (-(D.symm.toContinuousLinearMap.comp D')) = -D' := by
    apply ContinuousLinearMap.ext
    intro v
    change D (-(D.symm (D' v))) = -(D' v)
    rw [map_neg, D.apply_symm_apply]
  have hcomp := (affineMatrixLpLift_comp_apply D.toContinuousLinearMap
    (-(D.symm.toContinuousLinearMap.comp D')) u).symm
  calc
    _ = affineMatrixLpLift D' u + affineMatrixLpLift
        (D.toContinuousLinearMap.comp (-(D.symm.toContinuousLinearMap.comp D'))) u :=
      congrArg (fun w => affineMatrixLpLift D' u + w) hcomp
    _ = 0 := by rw [hmatrix, map_neg, ContinuousLinearMap.neg_apply, add_neg_cancel]

/-- The same cancellation accompanies the actual derivative of a
    differentiable family of invertible metric factors. -/
theorem affineMatrix_metric_factor_derivative {J : Set ℝ} {t : ℝ}
    {D : ℝ → C³ ≃L[ℂ] C³} {D' : MatrixMap}
    (hD : HasDerivWithinAt (fun s => (D s).toContinuousLinearMap) D' J t) :
    HasDerivWithinAt (fun s => affineMatrixLpLift (D s).toContinuousLinearMap)
        (affineMatrixLpLift D') J t ∧
      ∀ u : Packet, affineMatrixLpLift D' u + affineMatrixLpLift (D t).toContinuousLinearMap
        (affineMatrixLpLift (-((D t).symm.toContinuousLinearMap.comp D')) u) = 0 := by
  exact ⟨affineMatrixLpLift_hasDerivWithinAt hD, affineMatrix_metric_stretch_cancellation (D t) D'⟩

/-- The metric factor used by the affine one-form equation is the
    complexified inverse transpose of the physical frame. -/
theorem affineFrameInverseTranspose_hasDerivWithinAt {J : Set ℝ} {t : ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J t) :
    HasDerivWithinAt (fun s => (affineFrameInverseTranspose (F s)).toContinuousLinearMap)
      (complexAffineOperator (spatialTranspose
        (-((F t).symm.toContinuousLinearMap.comp (F'.comp (F t).symm.toContinuousLinearMap))))) J t := by
  have h := complexAffineOperator.hasFDerivAt.comp_hasDerivWithinAt t
    (spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt t (affineFrame_symm_hasDerivWithinAt hF))
  exact h

/-- The inverse-transpose frame supplies the metric-factor derivative and
    its cancelling stretch in the packet Hilbert space. -/
theorem affineFrame_metric_factor_derivative {J : Set ℝ} {t : ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J t) :
    let D := affineFrameInverseTranspose (F t)
    let D' := complexAffineOperator (spatialTranspose
      (-((F t).symm.toContinuousLinearMap.comp (F'.comp (F t).symm.toContinuousLinearMap))))
    HasDerivWithinAt (fun s => affineMatrixLpLift (affineFrameInverseTranspose (F s)).toContinuousLinearMap)
        (affineMatrixLpLift D') J t ∧
      ∀ u : Packet, affineMatrixLpLift D' u + affineMatrixLpLift D.toContinuousLinearMap
        (affineMatrixLpLift (-(D.symm.toContinuousLinearMap.comp D')) u) = 0 := by
  exact affineMatrix_metric_factor_derivative (affineFrameInverseTranspose_hasDerivWithinAt hF)

end NavierStokes
