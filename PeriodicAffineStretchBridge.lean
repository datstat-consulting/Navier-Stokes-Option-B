import PeriodicLowFrequencyTransport
import AffineFrameAdjointDecay

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- The affine derivative term in the periodic low-frequency equation is
    exactly the one-form frame stretch used in the annular generator. -/
theorem periodicLowStrain_eq_affineFrameStretch
    (a : ℝ) (e : Space ≃L[ℝ] Space) (A : Space →L[ℝ] Space) (w : Space) :
    let F' := a⁻¹ ^ 2 • A.comp e.toContinuousLinearMap
    spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap w) =
      spatialTranspose (a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap))) w := by
  intro F'
  rw [← ContinuousLinearMap.comp_smul]
  change _ = spatialTranspose (e.symm.toContinuousLinearMap.comp F') w
  rw [spatialTranspose_comp, ContinuousLinearMap.comp_apply]

set_option maxHeartbeats 5000000 in
/-- On a real field represented in packet L², the generator's affine
    stretch agrees almost everywhere with the periodic strain term. -/
theorem ae_affineFramePacketStretch_eq_periodicLowStrain
    (a : ℝ) (e : Space ≃L[ℝ] Space) (A : Space →L[ℝ] Space)
    (u : Packet) (w : V → Space)
    (hu : ∀ᵐ y ∂(volume : Measure V), u y = complexAffineVelocity (w y)) :
    let F' := a⁻¹ ^ 2 • A.comp e.toContinuousLinearMap
    ∀ᵐ y ∂(volume : Measure V),
      affineFramePacketStretch e F' u y = complexAffineVelocity
        (spatialTranspose (a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap))) (w y)) := by
  intro F'
  let B := (spatialTranspose F').comp (spatialTranspose e.symm.toContinuousLinearMap)
  let C := complexAffineOperator B
  filter_upwards [hu, C.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) u] with y hy hC
  change C.compLpL 2 (volume : Measure V) u y = _
  rw [hC, hy, complexAffineOperator_apply_real]
  change complexAffineVelocity (spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (w y))) = _
  rw [periodicLowStrain_eq_affineFrameStretch]

end NavierStokes
