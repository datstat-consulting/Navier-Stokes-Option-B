import AffineFixedMatrixEnvelope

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

/-- The pointwise matrix action is a bounded real-linear map of the
    matrix coefficient into operators on packet space. -/
noncomputable def affineMatrixLpLift : MatrixMap →L[ℝ] (Packet →L[ℝ] Packet) := by
  let L : MatrixMap →ₗ[ℝ] (Packet →L[ℝ] Packet) :=
    { toFun := fun M => (M.compLpL 2 (volume : Measure V)).restrictScalars ℝ
      map_add' := by
        intro M N
        apply ContinuousLinearMap.ext
        intro u
        exact congrArg (fun T : Packet →ₗ[ℝ] Packet => T u)
          (map_add affinePointwiseOperatorFamily M N)
      map_smul' := by
        intro c M
        apply ContinuousLinearMap.ext
        intro u
        exact congrArg (fun T : Packet →ₗ[ℝ] Packet => T u)
          (map_smul affinePointwiseOperatorFamily c M) }
  refine L.mkContinuous 1 ?_
  intro M
  change ‖(M.compLpL 2 (volume : Measure V)).restrictScalars ℝ‖ ≤ 1 * ‖M‖
  rw [ContinuousLinearMap.norm_restrictScalars]
  simpa only [one_mul] using M.norm_compLpL_le (p := 2) (μ := (volume : Measure V))

theorem affineMatrixLpLift_apply (M : MatrixMap) (u : Packet) :
    affineMatrixLpLift M u = M.compLpL 2 (volume : Measure V) u := rfl

/-- Differentiating a time-dependent frame coefficient commutes with its
    action on packet space. -/
theorem affineMatrixLpLift_hasDerivWithinAt {J : Set ℝ} {t : ℝ}
    {M : ℝ → MatrixMap} {M' : MatrixMap} (hM : HasDerivWithinAt M M' J t) :
    HasDerivWithinAt (fun s => affineMatrixLpLift (M s)) (affineMatrixLpLift M') J t :=
  affineMatrixLpLift.hasFDerivAt.comp_hasDerivWithinAt t hM

end NavierStokes
