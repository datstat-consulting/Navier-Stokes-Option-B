import PeriodicAffineCutoffWeakMomentum
import PeriodicAffineCutoffSchwartz
import PeriodicAffineCutoffDiffusionBridge
import PeriodicAffineStretchBridge
import RootPhysicalFourierResidualPairing

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 7000000 in
/-- Subtracting the affine stretch and metric diffusion from the raw
    cutoff momentum leaves the exact low, high, shell, and pressure work. -/
theorem SolvesOn.exists_periodicAffineCutoff_packet_source_split
    {T ν M origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (ht : physicalTime scale origin t ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (U G : Packet) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let P := affinePressure clock center B p
    let χS (x : Space) := χ (chart.symm x)
    let Vcut : Velocity := fun z => χS z.1 • W z
    let Q : Pressure := fun z => χS z.1 * P z
    let lowSnapshot := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let F' := (scale : ℝ)⁻¹ ^ 2 • (fderiv ℝ lowSnapshot (center t)).comp (F t).toContinuousLinearMap
    let low := parabolicAffineRemainderDrift scale (F t) lowSnapshot (center t)
    let high (x : Space) := u (affineSpacetime clock center B (x, t)) -
      lowSnapshot (affineSpacetime clock center B (x, t)).1
    let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p
    (∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut (chart y, t))) →
    (∀ᵐ y ∂vol, G y = complexAffineVelocity (R (chart y, t))) →
    ∃ z₂ : Packet, RepresentsFourierSobolev 2 U z₂ ∧
      ∀ᵐ y ∂vol,
        (G - (affineFramePacketStretch (F t) F' U +
          ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) z₂)) y =
        complexAffineVelocity
          (-spatialFDeriv Vcut (chart y, t) (χS (chart y) • low (chart y)) -
            χS (chart y) • spatialFDeriv W (chart y, t) ((scale : ℝ)⁻¹ • (F t).symm (high (chart y))) +
            affineLowFrequencyCutoffResidual (F t) ν ((scale : ℝ)⁻¹ ^ 2) χS W P low (chart y, t) -
            (scale : ℝ)⁻¹ ^ 2 • spatialPressureGradient Q (chart y, t)) := by
  intro clock B W P χS Vcut Q lowSnapshot F' low high R hU hG
  let slice (x : Space) := Vcut (x, t)
  have hPosition : ContDiff ℝ ∞ (fun x : Space => B t x + center t) :=
    (B t).contDiff.add contDiff_const
  have hW : ContDiff ℝ ∞ (fun x : Space => W (x, t)) :=
    (spatialTranspose (B t).toContinuousLinearMap).contDiff.comp
      ((smooth_space_slice hu.velocitySmooth ht).comp hPosition)
  have hSlice : ContDiff ℝ ∞ slice := (hχ.comp chart.symm.contDiff).smul hW
  obtain ⟨f, hf, _⟩ :=
    hu.exists_periodicOneForm_cutoffSchwartzTransport (M := M) scale center F ht χ hχ hχc
  obtain ⟨z₂, hz₂⟩ := exists_rootSchwartzTestFourierSobolevCoordinate 2 f
  have hUEq : U = f.toLp 2 vol := by
    apply Lp.ext
    filter_upwards [hU, f.coeFn_toLp 2 vol] with y huy hfy
    exact huy.trans ((hf y).symm.trans hfy.symm)
  let stretch := affineFramePacketStretch (F t) F' U
  let diffusion := affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) z₂
  have hStretch := ae_affineFramePacketStretch_eq_periodicLowStrain (scale : ℝ) (F t)
    (fderiv ℝ lowSnapshot (center t)) U (fun y => slice (chart y)) hU
  have hDiffusion := affinePhysicalMetricDiffusion_eq_chart_affineDiffusion (F t) slice hSlice f hf hz₂
  refine ⟨z₂, ?_, ?_⟩
  · rwa [hUEq]
  · change ∀ᵐ y ∂vol, (G - (stretch + ν • diffusion)) y = _
    filter_upwards [Lp.coeFn_sub G (stretch + ν • diffusion), Lp.coeFn_add stretch (ν • diffusion),
      Lp.coeFn_smul ν diffusion, hG, hStretch, hDiffusion] with y hSub hAdd hScale hGy hSy hDy
    rw [hSub, Pi.sub_apply, hAdd, Pi.add_apply, hScale, Pi.smul_apply, hGy]
    change stretch y = _ at hSy
    change diffusion y = complexAffineVelocity (affineDiffusion (F t) Vcut (chart y, t)) at hDy
    rw [hSy, hDy]
    change complexAffineVelocityCLM (R (chart y, t)) -
      (complexAffineVelocityCLM _ + ν • complexAffineVelocityCLM _) = complexAffineVelocityCLM _
    rw [← map_smul, ← map_add, ← map_sub]
    congr 1
    dsimp only [R, periodicAffineLowCutoffMomentumSource]
    abel

#print axioms SolvesOn.exists_periodicAffineCutoff_packet_source_split

end NavierStokes
