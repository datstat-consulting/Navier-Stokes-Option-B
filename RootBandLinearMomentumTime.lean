import AffineBandDiffusionCancellation
import AffineFrameAdjointDecay

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- The stretching and diffusion packets use the same Fourier band as the input. -/
theorem affineStretch_add_diffusion_mem_packetFourierBand {K : Set V}
    (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space) (ν : ℝ)
    {u z : Packet} (hu : u ∈ packetFourierBand K) (hz : RepresentsFourierSobolev 2 u z) :
    affineFramePacketStretch F F' u + ν • affinePhysicalMetricDiffusion (affineEuclideanFrame F) z ∈
      packetFourierBand K := by
  let A := affineEuclideanFrame F
  have hStretch : affineFramePacketStretch F F' u ∈ packetFourierBand K := by
    change (complexAffineOperator ((spatialTranspose F').comp
      (spatialTranspose F.symm.toContinuousLinearMap))).compLpL 2 vol u ∈ packetFourierBand K
    exact packetFourierBand_compLpL K _ hu
  have hDiffusion : affinePhysicalMetricDiffusion A z ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (affinePhysicalMetricDiffusion A z) : Packet) ξ = 0
    filter_upwards [ae_fourier_physicalMetricDiffusion A u z hz, hu] with ξ hξ hzero hout
    rw [hξ, hzero hout]
    apply PiLp.ext
    intro i
    change affineMetricDiffusionSymbol A ξ • (0 : ℂ) = 0
    exact smul_zero _
  exact (packetFourierBand K).add_mem hStretch ((packetFourierBand K).smul_mem ν hDiffusion)

/-- A fixed order-two coordinate operator gives a continuous trajectory of
    physical stretching and diffusion packets on the active time set. -/
theorem continuousOn_affineStretch_add_diffusion {J : Set ℝ}
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space) (ν : ℝ)
    (Q : Packet →L[ℝ] Packet) (u : ℝ → Packet)
    (hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (hF' : ContinuousOn F' J) (hu : ContinuousOn u J) :
    ContinuousOn (fun t => affineFramePacketStretch (F t) (F' t) (u t) +
      ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) (Q (u t))) J := by
  let A (t : ℝ) := affineEuclideanFrame (F t)
  let chart := EuclideanSpace.equiv (Fin 3) ℝ
  have hAInv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) J := by
    change ContinuousOn (fun t => chart.symm.toContinuousLinearMap.comp
      ((F t).symm.toContinuousLinearMap.comp chart.toContinuousLinearMap)) J
    exact continuousOn_const.clm_comp (hInv.clm_comp continuousOn_const)
  have hStretch : ContinuousOn (fun t => affineFramePacketStretch (F t) (F' t)) J :=
    affineMatrixLpLift.continuous.comp_continuousOn
      (complexAffineOperator.continuous.comp_continuousOn
        ((spatialTranspose.continuous.comp_continuousOn hF').clm_comp
          (spatialTranspose.continuous.comp_continuousOn hInv)))
  have hBessel : ContinuousOn (fun t => affineBesselMetricDiffusion 1 le_rfl (A t)) J := by
    intro t ht
    exact tendsto_affineBesselMetricDiffusion le_rfl (hAInv t ht)
  let R := @physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 0 le_rfl
  have hDiffusion : ContinuousOn (fun t => affinePhysicalMetricDiffusion (A t)) J := by
    change ContinuousOn (fun t => R.comp (affineBesselMetricDiffusion 1 le_rfl (A t))) J
    exact continuousOn_const.clm_comp hBessel
  exact (hStretch.clm_apply hu).add
    ((hDiffusion.clm_apply (Q.continuous.comp_continuousOn hu)).const_smul ν)

end NavierStokes
