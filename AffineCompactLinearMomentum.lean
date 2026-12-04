import PeriodicAffineCutoffDiffusionBridge
import PeriodicAffineStretchBridge
import RootPhysicalFourierResidualPairing

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 3200000 in
/-- The same smooth compact chart slice supplies its order-two Fourier
    coordinate and the physical representative of stretch plus diffusion. -/
theorem exists_affineCompactLinearMomentum
    (ν : ℝ) (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space)
    (w : Space → Space) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (u : Packet) (hu : ∀ᵐ y ∂vol, u y = complexAffineVelocity (w (chart y))) :
    ∃ z₂ : Packet, RepresentsFourierSobolev 2 u z₂ ∧
      ∀ᵐ y ∂vol,
        (affineFramePacketStretch F F' u + ν • affinePhysicalMetricDiffusion (affineEuclideanFrame F) z₂) y =
          complexAffineVelocity (spatialTranspose (F.symm.toContinuousLinearMap.comp F') (w (chart y)) +
            ν • affineDiffusion F (fun z => w z.1) (chart y, 0)) := by
  let f := rootPhysicalTestSchwartz hw hwc
  have hf (y : V) : f y = complexAffineVelocity (w (chart y)) := rfl
  obtain ⟨z₂, hz₂⟩ := exists_rootSchwartzTestFourierSobolevCoordinate 2 f
  have hU : u = f.toLp 2 vol := by
    apply Lp.ext
    filter_upwards [hu, f.coeFn_toLp 2 vol] with y huy hfy
    rw [huy, hfy, hf]
  let stretch := affineFramePacketStretch F F' u
  let A := spatialTranspose (F.symm.toContinuousLinearMap.comp F')
  let C := complexAffineOperator A
  have hS : ∀ᵐ y ∂vol, stretch y = complexAffineVelocity (A (w (chart y))) := by
    filter_upwards [hu, C.coeFn_compLpL (p := 2) (μ := vol) u] with y hy hcy
    have hStretch : stretch = C.compLpL 2 vol u := by
      unfold stretch affineFramePacketStretch C A
      rw [spatialTranspose_comp]
      rfl
    rw [hStretch, hcy, hy, complexAffineOperator_apply_real]
  let diff := affinePhysicalMetricDiffusion (affineEuclideanFrame F) z₂
  have hD := affinePhysicalMetricDiffusion_eq_chart_affineDiffusion F w hw f hf hz₂
  refine ⟨z₂, ?_, ?_⟩
  · rwa [hU]
  · filter_upwards [Lp.coeFn_add stretch (ν • diff), Lp.coeFn_smul ν diff, hS, hD]
      with y hAdd hSm hSy hDy
    change (stretch + ν • diff) y = complexAffineVelocityCLM
      (A (w (chart y)) + ν • affineDiffusion F (fun z => w z.1) (chart y, 0))
    change diff y = _ at hDy
    rw [hAdd, Pi.add_apply, hSm, Pi.smul_apply, hSy, hDy, map_add, map_smul]
    rfl

#print axioms exists_affineCompactLinearMomentum

end NavierStokes
