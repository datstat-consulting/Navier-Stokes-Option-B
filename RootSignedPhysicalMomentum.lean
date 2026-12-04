import RootPhysicalProjectedStress
import RootBandedPacketMomentum
import RootCompactStressDivergence

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Pointwise

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- An exact signed ledger identity in the Bessel coordinate gives the
    same momentum in physical space, after taking the real representative
    of each packet. The convection and pressure belong to the same force. -/
theorem ae_rootPacketRealProjection_of_signed_momentum
    {s : ℝ} (hs : 0 ≤ s) (du linear convection residual : Packet)
    (A B G R : V → Space)
    (hA : ∀ᵐ x ∂vol, rootPacketRealProjection linear x = complexAffineVelocity (A x))
    (hBG : ∀ᵐ x ∂vol, rootPacketRealProjection convection x =
      complexAffineVelocity (B x) + complexAffineVelocity (G x))
    (hR : ∀ᵐ x ∂vol, rootPacketRealProjection residual x = complexAffineVelocity (R x)) :
    let J := negativeBesselSnapshot s hs
    J du - J linear + J convection = J residual →
    ∀ᵐ x ∂vol, rootPacketRealProjection du x = complexAffineVelocity (A x - B x - G x + R x) := by
  intro J hLedger
  have hEq : du - linear + convection = residual := by
    apply negativeBesselSnapshot_injective s hs
    change lowerFourierSobolev 0 s hs ((Lp.fourierTransformₗᵢ V C³) (du - linear + convection)) = J residual
    rw [map_add, map_sub, map_add, map_sub]
    exact hLedger
  have hPacket : du = linear - convection + residual := by
    rw [← hEq]
    abel
  let P := rootPacketRealProjection
  have hP : P du = P linear - P convection + P residual := by
    rw [hPacket, map_add, map_sub]
  change ∀ᵐ x ∂vol, P du x = complexAffineVelocity (A x - B x - G x + R x)
  rw [hP]
  filter_upwards [Lp.coeFn_sub (P linear) (P convection),
    Lp.coeFn_add (P linear - P convection) (P residual), hA, hBG, hR] with x hSub hAdd hLin hConv hForce
  rw [hAdd, Pi.add_apply, hSub, Pi.sub_apply, hLin, hConv, hForce]
  change complexAffineVelocityCLM (A x) - (complexAffineVelocityCLM (B x) + complexAffineVelocityCLM (G x)) +
    complexAffineVelocityCLM (R x) = complexAffineVelocityCLM (A x - B x - G x + R x)
  rw [map_add, map_sub, map_sub]
  abel

set_option maxHeartbeats 1200000 in
/-- Read the exact signed ledger of the real affine-lowered velocity on
    one slice. The raw convection and pressure gradient are reconstructed
    from the same stress, including the part outside the velocity band. -/
theorem ae_rootBandRealVelocity_momentum_of_signed_stress_ledger
    {K : Set V} (hK : IsCompact K) (u : ℝ → Packet) (t : ℝ)
    (hu : u t ∈ packetFourierBand K) (hReal : rootPacketRealProjection (u t) = u t)
    (F : Space ≃L[ℝ] Space) (hLeray : affinePhysicalLeray (affineFrameInverseTranspose F) (u t) = u t)
    {c : ℝ} (hc : 0 < c)
    (hEll : ∀ ξ : V, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    (S : Stress) (p : Pressure) (hp : Continuous (fun x : Space => p (x, t)))
    (hpRep : ∀ᵐ x ∂vol, p (chart x, t) = (rootRecoveredStressPressure F hc hEll S x).re)
    {s : ℝ} (hs : 1 ≤ s) (du linear residual : Packet) (A R : V → Space)
    (hA : ∀ᵐ x ∂vol, rootPacketRealProjection linear x = complexAffineVelocity (A x))
    (hR : ∀ᵐ x ∂vol, rootPacketRealProjection residual x = complexAffineVelocity (R x)) :
    let D := (affineFrameInverseTranspose F).toContinuousLinearMap
    let M := D.adjoint.comp D
    let J := negativeBesselSnapshot s (zero_le_one.trans hs)
    let w := rootBandRealVelocity K hK u
    ((velocityPressureStressL1 (u t) (M.compLpL 2 vol (u t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S : V → ComplexPressureStress)) →
    J du - J linear + affineBesselStressDivergence (affineFrameInverseTranspose F) s hs S = J residual →
    ∀ᵐ x ∂vol, rootPacketRealProjection du x = complexAffineVelocity
      (A x - spatialFDeriv w (chart x, t) (affineSharp F (w (chart x, t))) -
        spatialPressureGradient p (chart x, t) + R x) := by
  intro D M J w hStress hLedger
  have hS : ∀ᵐ ξ ∂vol, ξ ∉ K + K → (𝓕 S : Stress) ξ = 0 :=
    ae_fourier_affineVelocityStress_zero_off_doubleBand hK M (u t) S hu hStress
  obtain ⟨B, hB, hBFourier, hBRep⟩ :=
    exists_rootBandSelfConvectionDivergencePacket hK F (u t) hu hReal hLeray S t hStress
  obtain ⟨C, _, hC, hCRep⟩ :=
    exists_compactProjectedStressPacket F hc hEll (hK.add hK) S hS p t hp hpRep hs B hB hBFourier
  let transport (x : V) := spatialFDeriv w (chart x, t) (affineSharp F (w (chart x, t)))
  have hConv : ∀ᵐ x ∂vol, rootPacketRealProjection C x =
      complexAffineVelocity (transport x) + complexAffineVelocity (spatialPressureGradient p (chart x, t)) := by
    filter_upwards [hBRep, hCRep] with x hb hc
    exact hc.trans (congrArg (fun z => z + complexAffineVelocity (spatialPressureGradient p (chart x, t))) hb)
  have hSigned : J du - J linear + J C = J residual := by
    change J du - J linear + negativeBesselSnapshot s (zero_le_one.trans hs) C = J residual
    rw [hC]
    exact hLedger
  exact ae_rootPacketRealProjection_of_signed_momentum (zero_le_one.trans hs) du linear C residual
    A transport (fun x => spatialPressureGradient p (chart x, t)) R hA hConv hR hSigned

end NavierStokes
