import RootFullStressForcePath
import RootSignedStressCutoffEnergy

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Pointwise

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 2200000 in
/-- The signed ledger in the weak coordinate supplies the actual real
    force in the cutoff identity. Its support and continuity follow from
    the linear packets and the full represented self-convection stress. -/
theorem exists_affineCutoffEnergy_balance_of_rootWeakStressLedger
    {a b ν : ℝ} (hab : a < b) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {K : Set V} (hK : IsCompact K) (u du linear ledger : ℝ → Packet) (S : ℝ → Stress)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    {s c : ℝ} (hs : 1 ≤ s) (hc : 0 < c) :
    let J := Icc a b
    let L := K ∪ (K + K)
    let hL := hK.union (hK.add hK)
    let neg := negativeBesselSnapshot s (zero_le_one.trans hs)
    let w := rootBandRealVelocity K hK u
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    let D (t : ℝ) := (affineFrameInverseTranspose (F t)).toContinuousLinearMap
    let M (t : ℝ) := (D t).adjoint.comp (D t)
    let A (t : ℝ) := (affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint
    let accel (x : Space) (t : ℝ) :=
      spatialTranspose (F' t) (spatialTranspose (F t).symm.toContinuousLinearMap (w (x, t))) +
        ν • affineDiffusion (F t) w (x, t)
    (∀ t ∈ J, HasDerivWithinAt u (du t) J t) → ContinuousOn du J → ContinuousOn linear J →
    (∀ t ∈ J, u t ∈ packetFourierBand K ∧ rootPacketRealProjection (u t) = u t ∧
      affinePhysicalLeray (affineFrameInverseTranspose (F t)) (u t) = u t) →
    (∀ t ∈ J, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) J t) →
    (∀ t ∈ J, linear t ∈ packetFourierBand K) →
    (∀ t ∈ J, (velocityPressureStressL1 (u t) ((M t).compLpL 2 vol (u t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress)) →
    (∀ t ∈ J, ∀ᵐ x ∂vol, rootPacketRealProjection (linear t) x = complexAffineVelocity (accel (chart x) t)) →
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
  intro J L hL neg w v D M A accel hdu hduc hLinc hu hF hLinBand hS hLinear hLedger hEll
  have huCont : ContinuousOn u J := fun t ht => (hdu t ht).continuousWithinAt
  have hFrame : ContinuousOn (fun t => (F t).toContinuousLinearMap) J := fun t ht => (hF t ht).continuousWithinAt
  have hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  have hMetric : ContinuousOn M J := by
    have hSharp : ContinuousOn (fun t => affineSharp (F t)) J :=
      hInv.clm_comp (spatialTranspose.continuous.comp_continuousOn hInv)
    exact (complexAffineOperator.continuous.comp_continuousOn hSharp).congr
      (fun t _ => affineFramePressureMetric_eq_complexAffineOperator (F t))
  have hSc : ContinuousOn S J := continuousOn_rootSelfConvectionStress_of_same_slices hK huCont
    (fun t ht => (hu t ht).1) hMetric hS
  have hSBand (t : ℝ) (ht : t ∈ J) : ∀ᵐ ξ ∂vol, ξ ∉ K + K → (𝓕 (S t) : Stress) ξ = 0 :=
    ae_fourier_affineVelocityStress_zero_off_doubleBand hK (M t) (u t) (S t) (hu t ht).1 (hS t ht)
  have hDuBand (t : ℝ) (ht : t ∈ J) : du t ∈ packetFourierBand K :=
    hasDerivWithinAt_mem_packetFourierBand hK.isClosed.measurableSet hab ht
      (fun r hr => (hu r hr).1) (hdu t ht)
  obtain ⟨force, hForce, hCoord⟩ := exists_continuous_rootSignedMomentumForce (hK.add hK) hs F S du linear
    hFrame hInv hSc hSBand hduc hLinc (fun t ht => ⟨hDuBand t ht, hLinBand t ht⟩)
  have hRead (t : ℝ) (ht : t ∈ J) : force t ∈ packetFourierBand L ∧ neg (force t) = ledger t :=
    ⟨(hCoord t ht).1, (hCoord t ht).2.trans (hLedger t ht)⟩
  obtain ⟨P, p, hP, hPRep, hp, hEnergy⟩ := exists_affineCutoffEnergy_balance_of_signed_rootStressLedger
    hab hχ hχc hK hL u du linear force S F F' hs hc hdu hu hF hForce (fun t ht => (hRead t ht).1) hS hLinear
    (fun t ht => (hCoord t ht).2.symm) hEll
  exact ⟨force, P, p, hRead, hP, hPRep, continuousOn_rootBandRealVelocity hL hForce, hp, hEnergy⟩

end NavierStokes
