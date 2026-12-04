import RootFiniteProjectedVelocitySobolev
import RootAffineWeakLedgerCutoffEnergy
import RootAffinePressureEllipticity
import RootSignedLedgerStripBudget

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Pointwise SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

attribute [local irreducible] affinePhysicalLeray affineFrameInverseTranspose rootPacketRealProjection
  finiteRootVelocity rootBandRealVelocity affinePhysicalMetricDiffusion affineFramePacketStretch
  affineBesselStressDivergence affineBesselConvectionL1 negativeBesselSnapshot

set_option maxHeartbeats 550000 in
/-- The projected finite mask satisfies cutoff energy with the pressure
    recovered from its exact represented self-convection stress. -/
theorem exists_affineCutoffEnergy_pressure_of_realAffineProjected_finiteRootVelocity
    {a b ν : ℝ} (hab : a < b) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ι : Type*} (I : Finset ι) (g : ι → V → ℝ)
    (hg : ∀ j, Measurable (g j)) (hg₁ : ∀ j ξ, |g j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hSym : ∀ ξ ∈ K, -ξ ∈ K)
    (hOff : ∀ j ∈ I, ∀ ξ ∉ K, g j ξ = 0)
    (mask : ℝ → ι → V × V → ℝ) (hm : ∀ t j, Measurable (mask t j))
    (hm₁ : ∀ t j z, |mask t j z| ≤ 1)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (u du z₂ residual : ℝ → Packet) {c : ℝ} (hc : 0 < c)
    (hEll : ∀ t ∈ Icc a b, ∀ ξ : V,
      c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2) :
    let J := Icc a b
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let U (t : ℝ) := finiteRootVelocity I g hg hg₁ ψ hψ (mask t) (hm t) (hm₁ t) (u t)
    let D (t : ℝ) := affineFrameInverseTranspose (F t)
    let M (t : ℝ) := (D t).toContinuousLinearMap.adjoint.comp (D t).toContinuousLinearMap
    let W (t : ℝ) := rootPacketRealProjection (affinePhysicalLeray (D t) (U t))
    let w := rootBandRealVelocity K hK W
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    let L := K ∪ (K + K)
    let hL := hK.union (hK.add hK)
    let neg := negativeBesselSnapshot (F := C³) 3 (by norm_num)
    (∀ t ∈ J, HasDerivWithinAt W (du t) J t) → ContinuousOn du J →
    (∀ t ∈ J, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) J t) →
    ContinuousOn F' J →
    (∀ᵐ t ∂μ, rootOrderThreeSignedAffineLedger ν (F t) (F' t) (W t) (du t) (z₂ t) (residual t)) →
    ∃ (force : ℝ → Packet) (S : ℝ → Stress) (P : ℝ → Lp ℂ 2 vol) (p : Pressure),
      let R := rootBandRealVelocity L hL force
      (∀ t ∈ J, force t ∈ packetFourierBand L) ∧
      ((fun t => neg (force t)) =ᵐ[μ] residual) ∧
      ContinuousOn S J ∧
      (∀ t ∈ J, (velocityPressureStressL1 (W t) ((M t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
        =ᵐ[vol] (S t : V → ComplexPressureStress)) ∧
      (∀ t (ht : t ∈ J), P t = rootRecoveredStressPressure (F t) hc (hEll t ht) (S t)) ∧
      ContinuousOn P J ∧
      (∀ t ∈ J, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) ∧
      ContinuousOn R (univ ×ˢ J) ∧ ContinuousOn p (univ ×ˢ J) ∧
      affineCutoffEnergy χ F w b +
        ν * (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) w (x, t)) =
        affineCutoffEnergy χ F w a +
          (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R (x, t))) +
          (∫ t in a..b, ∫ x, affineCutoffBoundaryWork χ F w v p ν 1 (x, t)) := by
  intro J μ U D M W w v L hL neg hdu hduc hF hF' hLedger
  obtain ⟨Q, hQ, hBand, _⟩ := exists_orderTwo_realAffineProjected_finiteRootVelocity
    I g hg hg₁ ψ hψ hK hSym hOff mask hm hm₁ F u
  have hWBand (t : ℝ) : W t ∈ packetFourierBand K := (hBand t).1
  have hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  have hW : ContinuousOn W J := fun t ht => (hdu t ht).continuousWithinAt
  have hSharp : ContinuousOn (fun t => affineSharp (F t)) J :=
    hInv.clm_comp (spatialTranspose.continuous.comp_continuousOn hInv)
  have hM : ContinuousOn M J := (complexAffineOperator.continuous.comp_continuousOn hSharp).congr
    (fun t _ => affineFramePressureMetric_eq_complexAffineOperator (F t))
  obtain ⟨S, hSCont, hS⟩ := exists_continuous_rootSelfConvectionStress_of_band hK hW (fun t _ => hWBand t) hM
  have hs : (1 : ℝ) ≤ 3 := by norm_num
  let linear (t : ℝ) := affineFramePacketStretch (F t) (F' t) (W t) +
    ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) (Q (W t))
  let ledger (t : ℝ) := neg (du t) - neg (linear t) + affineBesselStressDivergence (D t) 3 hs (S t)
  have hTime : ∀ᵐ t ∂μ, t ∈ J :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
  have hLedgerRep : ledger =ᵐ[μ] residual := by
    filter_upwards [hTime, hLedger] with t ht hSigned
    rcases hSigned with ⟨hz, hEq⟩
    have hz₂ : z₂ t = Q (W t) := hz.unique (hQ (W t) (hWBand t))
    have hConv : affineBesselConvectionL1 (D t) (M t) (W t) (W t) =
        affineBesselStressDivergence (D t) 3 hs (S t) := by
      unfold affineBesselConvectionL1
      exact affineBesselStressDivergenceL1_eq_of_ae (D t) _ (S t) (hS t ht)
    change neg (du t) - neg (affineFramePacketStretch (F t) (F' t) (W t) +
      ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) (z₂ t)) +
      affineBesselConvectionL1 (D t) (M t) (W t) (W t) = residual t at hEq
    rw [hz₂, hConv] at hEq
    exact hEq
  obtain ⟨force, P, p, hForce, hP, hpRep, hR, hp, hEnergy⟩ :=
    exists_affineCutoffEnergy_balance_of_affineWeakStressLedger hab hχ hχc hK W du ledger S Q hQ F F'
      hs hc hdu hduc (fun t _ => hBand t) hF hF' hS (fun _ _ => rfl) hEll
  have hForceRep : (fun t => neg (force t)) =ᵐ[μ] residual := by
    filter_upwards [hTime, hLedgerRep] with t ht hEq
    exact (hForce t ht).2.trans hEq
  obtain ⟨P₀, hP₀, hP₀cont, _⟩ := exists_continuous_rootSelfConvectionPressurePacket_on_strip
    hK hc F W S hInv hW (fun t _ => hWBand t) hS hEll
  have hPCont : ContinuousOn P J := hP₀cont.congr (fun t ht => (hP t ht).trans (hP₀ t ht).symm)
  exact ⟨force, S, P, p, fun t ht => (hForce t ht).1, hForceRep, hSCont, hS, hP, hPCont, hpRep, hR, hp, hEnergy⟩

set_option maxHeartbeats 370000 in
/-- The actual projected finite mask satisfies cutoff energy on each smooth
    strip of its signed ledger. The reconstructed force has the given
    order-minus-three residual coordinate almost everywhere on that strip. -/
theorem exists_affineCutoffEnergy_balance_of_realAffineProjected_finiteRootVelocity
    {a b ν : ℝ} (hab : a < b) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ι : Type*} (I : Finset ι) (g : ι → V → ℝ)
    (hg : ∀ j, Measurable (g j)) (hg₁ : ∀ j ξ, |g j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hSym : ∀ ξ ∈ K, -ξ ∈ K)
    (hOff : ∀ j ∈ I, ∀ ξ ∉ K, g j ξ = 0)
    (mask : ℝ → ι → V × V → ℝ) (hm : ∀ t j, Measurable (mask t j))
    (hm₁ : ∀ t j z, |mask t j z| ≤ 1)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (u du z₂ residual : ℝ → Packet) :
    let J := Icc a b
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let U (t : ℝ) := finiteRootVelocity I g hg hg₁ ψ hψ (mask t) (hm t) (hm₁ t) (u t)
    let D (t : ℝ) := affineFrameInverseTranspose (F t)
    let W (t : ℝ) := rootPacketRealProjection (affinePhysicalLeray (D t) (U t))
    let w := rootBandRealVelocity K hK W
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    let L := K ∪ (K + K)
    let hL := hK.union (hK.add hK)
    let neg := negativeBesselSnapshot (F := C³) 3 (by norm_num)
    (∀ t ∈ J, HasDerivWithinAt W (du t) J t) → ContinuousOn du J →
    (∀ t ∈ J, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) J t) →
    ContinuousOn F' J →
    (∀ᵐ t ∂μ, rootOrderThreeSignedAffineLedger ν (F t) (F' t) (W t) (du t) (z₂ t) (residual t)) →
    ∃ (force : ℝ → Packet) (p : Pressure),
      let R := rootBandRealVelocity L hL force
      (∀ t ∈ J, force t ∈ packetFourierBand L) ∧
      ((fun t => neg (force t)) =ᵐ[μ] residual) ∧
      ContinuousOn R (univ ×ˢ J) ∧ ContinuousOn p (univ ×ˢ J) ∧
      affineCutoffEnergy χ F w b +
        ν * (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) w (x, t)) =
        affineCutoffEnergy χ F w a +
          (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R (x, t))) +
          (∫ t in a..b, ∫ x, affineCutoffBoundaryWork χ F w v p ν 1 (x, t)) := by
  intro J μ U D W w v L hL neg hdu hduc hF hF' hLedger
  have hFCont : ContinuousOn (fun t => (F t).toContinuousLinearMap) J :=
    fun t ht => (hF t ht).continuousWithinAt
  obtain ⟨c, hc, hEll⟩ := exists_affinePressureEllipticity_of_continuousOn isCompact_Icc F hFCont
  obtain ⟨force, _, _, p, hForce, hResidual, _, _, _, _, _, hR, hp, hEnergy⟩ :=
    exists_affineCutoffEnergy_pressure_of_realAffineProjected_finiteRootVelocity hab hχ hχc
      I g hg hg₁ ψ hψ hK hSym hOff mask hm hm₁ F F' u du z₂ residual hc hEll hdu hduc hF hF' hLedger
  exact ⟨force, p, hForce, hResidual, hR, hp, hEnergy⟩

#print axioms exists_affineCutoffEnergy_pressure_of_realAffineProjected_finiteRootVelocity
#print axioms exists_affineCutoffEnergy_balance_of_realAffineProjected_finiteRootVelocity

end NavierStokes
