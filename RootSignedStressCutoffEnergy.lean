import RootBandRealCutoffEnergy
import RootSelfConvectionPressure
import RootSignedPhysicalMomentum

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 2000000 in
/-- The exact signed momentum of a real affine-Leray packet yields an
    energy balance with its recovered pressure and real residual packet.
    This is the finite-strip balance before taking weak gradient limits. -/
theorem exists_affineCutoffEnergy_balance_of_signed_rootStressLedger
    {a b ν : ℝ} (hab : a < b) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {K L : Set V} (hK : IsCompact K) (hL : IsCompact L)
    (u du linear residual : ℝ → Packet) (S : ℝ → Stress)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    {s c : ℝ} (hs : 1 ≤ s) (hc : 0 < c) :
    let J := Icc a b
    let neg := negativeBesselSnapshot s (zero_le_one.trans hs)
    let w := rootBandRealVelocity K hK u
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    let R := rootBandRealVelocity L hL residual
    let D (t : ℝ) := (affineFrameInverseTranspose (F t)).toContinuousLinearMap
    let M (t : ℝ) := (D t).adjoint.comp (D t)
    let A (t : ℝ) := (affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint
    let accel (x : Space) (t : ℝ) :=
      spatialTranspose (F' t) (spatialTranspose (F t).symm.toContinuousLinearMap (w (x, t))) +
        ν • affineDiffusion (F t) w (x, t)
    (∀ t ∈ J, HasDerivWithinAt u (du t) J t) →
    (∀ t ∈ J, u t ∈ packetFourierBand K ∧ rootPacketRealProjection (u t) = u t ∧
      affinePhysicalLeray (affineFrameInverseTranspose (F t)) (u t) = u t) →
    (∀ t ∈ J, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) J t) →
    ContinuousOn residual J → (∀ t ∈ J, residual t ∈ packetFourierBand L) →
    (∀ t ∈ J, (velocityPressureStressL1 (u t) ((M t).compLpL 2 vol (u t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress)) →
    (∀ t ∈ J, ∀ᵐ x ∂vol, rootPacketRealProjection (linear t) x = complexAffineVelocity (accel (chart x) t)) →
    (∀ t ∈ J, neg (du t) - neg (linear t) +
      affineBesselStressDivergence (affineFrameInverseTranspose (F t)) s hs (S t) = neg (residual t)) →
    ∀ hEll : ∀ t ∈ J, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖A t ξ‖ ^ 2,
    ∃ (P : ℝ → Lp ℂ 2 vol) (p : Pressure),
      (∀ t (ht : t ∈ J), P t = rootRecoveredStressPressure (F t) hc (hEll t ht) (S t)) ∧
      (∀ t ∈ J, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) ∧
      ContinuousOn p (univ ×ˢ J) ∧
      affineCutoffEnergy χ F w b +
        ν * (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) w (x, t)) =
        affineCutoffEnergy χ F w a +
          (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R (x, t))) +
          (∫ t in a..b, ∫ x, affineCutoffBoundaryWork χ F w v p ν 1 (x, t)) := by
  intro J neg w v R D M A accel hdu hu hF hR hRBand hS hLinear hLedger hEll
  have huCont : ContinuousOn u J := fun t ht => (hdu t ht).continuousWithinAt
  have hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  obtain ⟨P, p, hP, _, _, hp, hGrad, hSlice, hpRep, _⟩ :=
    exists_continuous_rootSelfConvectionPressure_on_strip hK hc F u S hInv huCont
      (fun t ht => (hu t ht).1) hS hEll
  refine ⟨P, p, hP, hpRep, hp, ?_⟩
  refine affineCutoffEnergy_balance_of_rootBandRealPacketMomentum (γ := 1) hab hχ hχc hK u du hdu
    (fun t ht => (hu t ht).1) F F' hF (fun t ht => (hu t ht).2.2) R p
    (continuousOn_rootBandRealVelocity hL hR) hp hGrad hSlice ?_
  intro t ht
  obtain ⟨hBand, hReal, hLeray⟩ := hu t ht
  have hpExact : ∀ᵐ x ∂vol, p (chart x, t) = (rootRecoveredStressPressure (F t) hc (hEll t ht) (S t) x).re := by
    rw [← hP t ht]
    exact hpRep t ht
  have hPhys := ae_rootBandRealVelocity_momentum_of_signed_stress_ledger hK u t hBand hReal
    (F t) hLeray hc (hEll t ht) (S t) p ((hSlice t ht).continuous) hpExact hs
    (du t) (linear t) (residual t) (fun x => accel (chart x) t) (fun x => R (chart x, t))
    (hLinear t ht) (ae_rootPacketRealProjection_eq_rootBandRealEvaluation hL (hRBand t ht))
    (hS t ht) (hLedger t ht)
  filter_upwards [hPhys] with x hx
  rw [hx]
  congr 1
  dsimp only [accel, v]
  rw [one_smul]
  abel

end NavierStokes
