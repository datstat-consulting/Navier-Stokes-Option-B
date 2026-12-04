import RootWeakLedgerCutoffEnergy
import RootBandPhysicalLinearMomentum
import RootBandLinearMomentumTime

open MeasureTheory Set
open scoped ContDiff ENNReal Pointwise

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 1800000 in
/-- The cutoff work of the signed weak ledger uses the actual affine
    stretching and metric diffusion packets. One order-two coordinate map
    serves all the velocity slices of the active band. -/
theorem exists_affineCutoffEnergy_balance_of_affineWeakStressLedger
    {a b ν : ℝ} (hab : a < b) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {K : Set V} (hK : IsCompact K) (u du ledger : ℝ → Packet) (S : ℝ → Stress)
    (Q : Packet →L[ℝ] Packet) (hQ : ∀ z ∈ packetFourierBand K, RepresentsFourierSobolev 2 z (Q z))
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    {s c : ℝ} (hs : 1 ≤ s) (hc : 0 < c) :
    let J := Icc a b
    let L := K ∪ (K + K)
    let hL := hK.union (hK.add hK)
    let neg := negativeBesselSnapshot s (zero_le_one.trans hs)
    let w := rootBandRealVelocity K hK u
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    let linear (t : ℝ) := affineFramePacketStretch (F t) (F' t) (u t) +
      ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) (Q (u t))
    let D (t : ℝ) := (affineFrameInverseTranspose (F t)).toContinuousLinearMap
    let M (t : ℝ) := (D t).adjoint.comp (D t)
    let A (t : ℝ) := (affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint
    (∀ t ∈ J, HasDerivWithinAt u (du t) J t) → ContinuousOn du J →
    (∀ t ∈ J, u t ∈ packetFourierBand K ∧ rootPacketRealProjection (u t) = u t ∧
      affinePhysicalLeray (affineFrameInverseTranspose (F t)) (u t) = u t) →
    (∀ t ∈ J, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) J t) → ContinuousOn F' J →
    (∀ t ∈ J, (velocityPressureStressL1 (u t) ((M t).compLpL 2 vol (u t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress)) →
    (∀ t ∈ J, neg (du t) - neg (linear t) +
      affineBesselStressDivergence (affineFrameInverseTranspose (F t)) s hs (S t) = ledger t) →
    ∀ hEll : ∀ t ∈ J, ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖A t ξ‖ ^ 2,
    ∃ (force : ℝ → Packet) (P : ℝ → Lp ℂ 2 vol) (p : Pressure),
      let R := rootBandRealVelocity L hL force
      (∀ t ∈ J, force t ∈ packetFourierBand L ∧ neg (force t) = ledger t) ∧
      (∀ t (ht : t ∈ J), P t = rootRecoveredStressPressure (F t) hc (hEll t ht) (S t)) ∧
      (∀ t ∈ J, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) ∧
      ContinuousOn R (univ ×ˢ J) ∧ ContinuousOn p (univ ×ˢ J) ∧
      affineCutoffEnergy χ F w b +
        ν * (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) w (x, t)) =
        affineCutoffEnergy χ F w a +
          (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R (x, t))) +
          (∫ t in a..b, ∫ x, affineCutoffBoundaryWork χ F w v p ν 1 (x, t)) := by
  intro J L hL neg w v linear D M A hdu hduc hu hF hF' hS hLedger hEll
  have huCont : ContinuousOn u J := fun t ht => (hdu t ht).continuousWithinAt
  have hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  have hLin : ContinuousOn linear J := continuousOn_affineStretch_add_diffusion F F' ν Q u hInv hF' huCont
  refine exists_affineCutoffEnergy_balance_of_rootWeakStressLedger hab hχ hχc hK u du linear ledger S F F'
    hs hc hdu hduc hLin hu hF ?_ hS ?_ hLedger hEll
  · intro t ht
    exact affineStretch_add_diffusion_mem_packetFourierBand (F t) (F' t) ν (hu t ht).1 (hQ (u t) (hu t ht).1)
  · intro t ht
    exact ae_rootBandRealVelocity_affineStretch_add_diffusion hK (F t) (F' t) ν u t (hu t ht).1 (Q (u t))
      (hQ (u t) (hu t ht).1)

end NavierStokes
