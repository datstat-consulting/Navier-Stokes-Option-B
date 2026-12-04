import RootCompactPressureRepresentative
import RootSelfConvectionPressurePacket

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Pointwise Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
local notation "PressurePacket" => Lp ℂ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 2200000 in
/-- The same stress as in the projected self-convection recovers the real
    pressure and its spatial gradient on the entire closed strip. Its
    Fourier band is determined by the velocity band. -/
theorem exists_continuous_rootSelfConvectionPressure_on_strip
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
    ∃ (P : ℝ → PressurePacket) (p : Pressure),
      (∀ t (ht : t ∈ J), P t = rootRecoveredStressPressure (F t) hc (hEll t ht) (S t)) ∧
      (∀ t ∈ J, ∀ᵐ ξ ∂vol, ξ ∉ K + K → (𝓕 (P t) : PressurePacket) ξ = 0) ∧
      ContinuousOn P J ∧ ContinuousOn p (univ ×ˢ J) ∧
      ContinuousOn (spatialPressureGradient p) (univ ×ˢ J) ∧
      (∀ t ∈ J, ContDiff ℝ ∞ (fun x => p (x, t))) ∧
      (∀ t ∈ J, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) ∧
      AEStronglyMeasurable p ((volume : Measure Space).prod ((volume : Measure ℝ).restrict J)) := by
  intro J D M A hF hW hBand hRep hEll
  obtain ⟨P, hP, hPc, hPBand⟩ :=
    exists_continuous_rootSelfConvectionPressurePacket_on_strip hK hc F W S hF hW hBand hRep hEll
  obtain ⟨p, hCont, _hFDeriv, hGrad, hSlice, hpRep, hpMeas⟩ :=
    exists_continuous_compactPressureRepresentative (hK.add hK) measurableSet_Icc P hPc hPBand
  exact ⟨P, p, hP, hPBand, hPc, hCont, hGrad, hSlice, hpRep, hpMeas⟩

end NavierStokes
