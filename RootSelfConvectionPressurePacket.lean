import RootCompactBandProduct
import RootPoissonPressurePacketPath
import RootSelfConvectionStressContinuity

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Pointwise Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
local notation "PressurePacket" => Lp ℂ 2 vol

set_option maxHeartbeats 1800000 in
/-- The scalar pressure packet uses the same represented stress as the
    projected self-convection. Its Fourier support is bounded by the
    sum of the velocity band with itself. -/
theorem exists_continuous_rootSelfConvectionPressurePacket_on_strip
    {K : Set V} (hK : IsCompact K) {a b c : ℝ} (hc : 0 < c)
    (F : ℝ → Space ≃L[ℝ] Space) (W : ℝ → Packet) (S : ℝ → Stress) :
    let J := Icc a b
    let D (t : ℝ) := (affineFrameInverseTranspose (F t)).toContinuousLinearMap
    let M (t : ℝ) := (D t).adjoint.comp (D t)
    let A (t : ℝ) := (affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint
    ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J →
    ContinuousOn W J → (∀ t ∈ J, W t ∈ packetFourierBand K) →
    (∀ t ∈ J, (velocityPressureStressL1 (W t) ((M t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress)) →
    ∀ hEll : ∀ t ∈ J, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖A t ξ‖ ^ 2,
    ∃ P : ℝ → PressurePacket,
      (∀ t (ht : t ∈ J), P t = rootRecoveredStressPressure (F t) hc (hEll t ht) (S t)) ∧
      ContinuousOn P J ∧
      ∀ t ∈ J, ∀ᵐ ξ ∂vol, ξ ∉ K + K → (𝓕 (P t) : PressurePacket) ξ = 0 := by
  intro J D M A hF hW hBand hRep hEll
  have hSharp : ContinuousOn (fun t => affineSharp (F t)) J :=
    hF.clm_comp (spatialTranspose.continuous.comp_continuousOn hF)
  have hM : ContinuousOn M J := (complexAffineOperator.continuous.comp_continuousOn hSharp).congr
    (fun t _ => affineFramePressureMetric_eq_complexAffineOperator (F t))
  have hS := continuousOn_rootSelfConvectionStress_of_same_slices hK hW hBand hM hRep
  have hStressBand (t : ℝ) (ht : t ∈ J) : ∀ᵐ ξ ∂vol, ξ ∉ K + K → (𝓕 (S t) : Stress) ξ = 0 :=
    ae_fourier_affineVelocityStress_zero_off_doubleBand hK (M t) (W t) (S t) (hBand t ht) (hRep t ht)
  exact exists_continuous_rootRecoveredPressurePacket_on_strip hc F S hF hS hStressBand hEll

end NavierStokes
