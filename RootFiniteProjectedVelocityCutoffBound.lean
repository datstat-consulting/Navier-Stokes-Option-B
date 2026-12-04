import RootFiniteProjectedVelocityCutoffEnergy
import RootAffineFluxBudget
import RootRealProjectedResidualWork
import PeriodicAffineHighClampedBundle
import PeriodicAffineOwnedReceiverCaps

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Pointwise SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The coefficient of the inverse-radius boundary work bound for the
    signed root energy balance. It uses only the strip's physical budgets. -/
noncomputable def affineCutoffBoundaryCoefficientOfRadialGradient (ν E B M L c a b : ℝ) : ℝ :=
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * B)
  let C := max 1 ‖spatialTranspose‖ * M
  let W₃ := (ENNReal.ofReal (Real.sqrt (E * U)) * (μ univ) ^ (1 / 12 : ℝ)).toReal
  let W₂ := (ENNReal.ofReal E * (μ univ) ^ (1 / 2 : ℝ)).toReal
  let U₄ := (ENNReal.ofReal E * (μ univ) ^ (1 / 4 : ℝ)).toReal
  let P₄₃ := c⁻¹ * (L * (L * (Real.sqrt (E * U) * U)))
  let G₂ := ‖spatialGradientTensorEquiv.symm.toContinuousLinearMap‖ * Real.sqrt B
  ((3 / 2 : ℝ) * C ^ 2) * ((C ^ 2 * W₃) * W₃ ^ 2) + C ^ 2 * (U₄ * P₄₃) +
    (9 * |ν| * C ^ 4) * (W₂ * G₂)

private theorem boundaryWork_eq_of_same_slice (χ : Space → ℝ)
    (F G : ℝ → Space ≃L[ℝ] Space) (w v v' : Velocity) (p : Pressure) (ν γ : ℝ)
    (z : Spacetime) (hFrame : F z.2 = G z.2) (hV : v z = v' z) :
    affineCutoffBoundaryWork χ F w v p ν γ z = affineCutoffBoundaryWork χ G w v' p ν γ z := calc
  _ = affineCutoffBoundaryWork χ (fun _ => F z.2) w (fun _ => v z) p ν γ z := rfl
  _ = affineCutoffBoundaryWork χ (fun _ => G z.2) w (fun _ => v' z) p ν γ z := by rw [hFrame, hV]
  _ = _ := rfl

private theorem rootRecoveredStressPressure_eq_of_frame_eq
    {F G : Space ≃L[ℝ] Space} (h : F = G) {c : ℝ} (hc : 0 < c)
    (hF : ∀ ξ : V, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    (hG : ∀ ξ : V, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame G).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    (S : Stress) : rootRecoveredStressPressure F hc hF S = rootRecoveredStressPressure G hc hG S := by
  subst G
  rfl

attribute [local irreducible] affinePhysicalLeray affineFrameInverseTranspose rootPacketRealProjection
  finiteRootVelocity rootBandRealVelocity negativeBesselSnapshot rootOrderThreeSignedAffineLedger

set_option maxHeartbeats 850000 in
/-- The radial flux estimate uses only the frame and pressure on the given
    strip. Clamping the frame outside preserves every term of the estimate. -/
theorem affineCutoffBoundaryWork_interval_le_of_radialGradient_budget_of_continuousOn
    {a b ν : ℝ} (hab : a ≤ b) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ x, |χ x| ≤ 1) {d radius : ℝ} (hd : 0 ≤ d)
    (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ d) (hRadius : 0 < radius)
    {K : Set V} (hK : IsCompact K) (W : ℝ → Packet) (hW : ContinuousOn W (Icc a b))
    (hBand : ∀ t, W t ∈ packetFourierBand K)
    (F : ℝ → Space ≃L[ℝ] Space) (hFInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    {E B M L c : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M) (hL : 0 ≤ L) (hc : 0 < c)
    (S : ℝ → Stress) (P : ℝ → Lp ℂ 2 vol) (p : Pressure) (hp : ContinuousOn p (univ ×ˢ Icc a b))
    (hEll : ∀ t ∈ Icc a b, ∀ ξ : V,
      c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    (hP : ∀ t (ht : t ∈ Icc a b), P t = rootRecoveredStressPressure (F t) hc (hEll t ht) (S t))
    (hpRead : ∀ t ∈ Icc a b, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let D (t : ℝ) := affineFrameInverseTranspose (F t)
    let A (t : ℝ) := (D t).toContinuousLinearMap.adjoint.comp (D t).toContinuousLinearMap
    let w := rootBandRealVelocity K hK W
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    let cut := scaledCutoff radius χ
    (∀ᵐ t ∂μ, rootPacketRealProjection (W t) = W t) →
    (∀ᵐ t ∂μ, ‖W t‖ ≤ E) →
    ((∫ t, (∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) ∂μ) ≤ B) →
    (∀ᵐ t ∂μ, ‖(F t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ᵐ t ∂μ, ‖A t‖ ≤ L) →
    (∀ᵐ t ∂μ, (velocityPressureStressL1 (W t) ((A t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress)) →
    |∫ t in a..b, ∫ x, affineCutoffBoundaryWork cut F w v p ν 1 (x, t)| ≤
      (2 * (radius⁻¹ * d)) * affineCutoffBoundaryCoefficientOfRadialGradient ν E B M L c a b := by
  intro μ D A w v cut hReal hEnergy hGrad hInvBound hA hStress
  let J := Icc a b
  have hTime : ∀ᵐ t ∂μ, t ∈ J :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
  let Fc (t : ℝ) := F (affineTimeClamp a b t)
  have hFc (t : ℝ) (ht : t ∈ J) : Fc t = F t := congrArg F (affineTimeClamp_eq ht)
  have hFcc : Continuous (fun t => (Fc t).symm.toContinuousLinearMap) :=
    hFInv.comp_continuous (continuous_affineTimeClamp a b) (affineTimeClamp_mem hab)
  have hEllc (t : ℝ) (ξ : V) : c * ‖ξ‖ ^ 2 ≤
      ‖(affineEuclideanFrame (Fc t)).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2 :=
    hEll (affineTimeClamp a b t) (affineTimeClamp_mem hab t) ξ
  let Dc (t : ℝ) := affineFrameInverseTranspose (Fc t)
  let Ac (t : ℝ) := (Dc t).toContinuousLinearMap.adjoint.comp (Dc t).toContinuousLinearMap
  have hAc (t : ℝ) (ht : t ∈ J) : Ac t = A t := by
    dsimp only [Ac, Dc, A, D]
    rw [hFc t ht]
  have hInvC : ∀ᵐ t ∂μ, ‖(Fc t).symm.toContinuousLinearMap‖ ≤ M := by
    filter_upwards [hTime, hInvBound] with t ht h
    simpa only [hFc t ht] using h
  have hMetric : ∀ᵐ t ∂μ, ‖Ac t‖ ≤ L := by
    filter_upwards [hTime, hA] with t ht h
    simpa only [hAc t ht] using h
  have hStressC : ∀ᵐ t ∂μ, (velocityPressureStressL1 (W t) ((Ac t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress) := by
    filter_upwards [hTime, hStress] with t ht h
    simpa only [hAc t ht] using h
  have hPressureC : ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, p (chart x, t) = (rootRecoveredStressPressure (Fc t) hc (hEllc t) (S t) x).re := by
    filter_upwards [hTime] with t ht
    have hPc := (hP t ht).trans (rootRecoveredStressPressure_eq_of_frame_eq (hFc t ht).symm hc
      (hEll t ht) (hEllc t) (S t))
    simpa only [← hPc] using hpRead t ht
  have hWMeas : AEStronglyMeasurable W μ :=
    (hW.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  obtain ⟨_, _, hGradBudget⟩ := exists_compactBand_radialFourierGradient_time_budget hK
  have hGradInt := (hGradBudget (μ := μ) (J := univ) MeasurableSet.univ W hWMeas
    hBand (Eventually.of_forall fun t ht => (ht (mem_univ t)).elim) hE hEnergy).1
  have hFlux := affineCutoffBoundaryWork_interval_le_of_radialGradient_budget (γ := 1) (ν := ν)
    hab hχ hχb hd hχd hK W hW hBand Fc hFcc hE hM hL hc S p hp hEllc
    hReal hEnergy hGradInt hGrad hInvC hMetric hStressC hPressureC hRadius
  let vc : Velocity := fun z => affineSharp (Fc z.2) (w z)
  have hFluxEq : (∫ t in a..b, ∫ x, affineCutoffBoundaryWork cut Fc w vc p ν 1 (x, t)) =
      ∫ t in a..b, ∫ x, affineCutoffBoundaryWork cut F w v p ν 1 (x, t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    apply congrArg (fun f : Space → ℝ => ∫ x, f x)
    funext x
    exact boundaryWork_eq_of_same_slice cut Fc F w vc v p ν 1 (x, t) (hFc t ht)
      (congrArg (fun A₀ => affineSharp A₀ (w (x, t))) (hFc t ht))
  rw [← hFluxEq]
  simpa only [affineCutoffBoundaryCoefficientOfRadialGradient, abs_one, one_mul] using hFlux

set_option maxHeartbeats 1050000 in
/-- The actual projected finite mask obeys the bounded signed cutoff
    balance on the original strip. The force work uses the owned force
    and the flux bound uses pressure recovered from the same mask. -/
theorem affineCutoffEnergy_le_of_realAffineProjected_finiteRootVelocity
    {a b ν : ℝ} (hab : a ≤ b) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχb : ∀ x, |χ x| ≤ 1)
    {d radius : ℝ} (hd : 0 ≤ d) (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ d) (hRadius : 0 < radius)
    {ι : Type*} (I : Finset ι) (g : ι → V → ℝ)
    (hg : ∀ j, Measurable (g j)) (hg₁ : ∀ j ξ, |g j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hSym : ∀ ξ ∈ K, -ξ ∈ K)
    (hOff : ∀ j ∈ I, ∀ ξ ∉ K, g j ξ = 0)
    (mask : ℝ → ι → V × V → ℝ) (hm : ∀ t j, Measurable (mask t j))
    (hm₁ : ∀ t j z, |mask t j z| ≤ 1)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (u du z₂ residual ownedForce : ℝ → Packet) (R : Velocity)
    {E B M L c : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M) (hL : 0 ≤ L) (hc : 0 < c)
    (hEll : ∀ t ∈ Icc a b, ∀ ξ : V,
      c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2) :
    let J := Icc a b
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let cut := scaledCutoff radius χ
    let U (t : ℝ) := finiteRootVelocity I g hg hg₁ ψ hψ (mask t) (hm t) (hm₁ t) (u t)
    let D (t : ℝ) := affineFrameInverseTranspose (F t)
    let A (t : ℝ) := (D t).toContinuousLinearMap.adjoint.comp (D t).toContinuousLinearMap
    let W (t : ℝ) := rootPacketRealProjection (affinePhysicalLeray (D t) (U t))
    let w := rootBandRealVelocity K hK W
    let neg := negativeBesselSnapshot (F := C³) 3 (by norm_num)
    (∀ t ∈ J, HasDerivWithinAt W (du t) J t) → ContinuousOn du J →
    (∀ t ∈ J, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) J t) →
    ContinuousOn F' J →
    (∀ᵐ t ∂μ, rootOrderThreeSignedAffineLedger ν (F t) (F' t) (W t) (du t) (z₂ t) (residual t)) →
    (∀ᵐ t ∂μ, neg (ownedForce t) = residual t) →
    (∀ᵐ t ∂μ, ∀ᵐ x ∂vol, cut (chart x) ≠ 0 →
      rootPacketRealProjection (ownedForce t) x = complexAffineVelocity (R (chart x, t))) →
    (∀ᵐ t ∂μ, ‖W t‖ ≤ E) →
    ((∫ t, (∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) ∂μ) ≤ B) →
    (∀ᵐ t ∂μ, ‖(F t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ᵐ t ∂μ, ‖A t‖ ≤ L) →
    affineCutoffEnergy cut F w b +
      ν * (∫ t in a..b, ∫ x, cut x ^ 2 * affineOneFormDissipation (F t) w (x, t)) ≤
      affineCutoffEnergy cut F w a +
        (∫ t in a..b, ∫ x, cut x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R (x, t))) +
        (2 * (radius⁻¹ * d)) * affineCutoffBoundaryCoefficientOfRadialGradient ν E B M L c a b := by
  intro J μ cut U D A W w neg hdu hduc hF hF' hLedger hOwned hOwnedRead hEnergy hGrad hInvBound hA
  rcases lt_or_eq_of_le hab with hab' | hEnd
  swap
  · subst b
    have hCoefficient : 0 ≤ affineCutoffBoundaryCoefficientOfRadialGradient ν E B M L c a a := by
      unfold affineCutoffBoundaryCoefficientOfRadialGradient
      dsimp only
      positivity
    simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr hRadius.le) hd)) hCoefficient)
  have hCut : ContDiff ℝ ∞ cut := hχ.comp (radius⁻¹ • ContinuousLinearMap.id ℝ Space).contDiff
  have hCutc : HasCompactSupport cut := hasCompactSupport_scaledCutoff hχc hRadius
  have hTime : ∀ᵐ t ∂μ, t ∈ J :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
  obtain ⟨force, S, P, p, hForceBand, hForce, _, hStress, hP, _, hpRead, _, hp, hBalance⟩ :=
    exists_affineCutoffEnergy_pressure_of_realAffineProjected_finiteRootVelocity hab' hCut hCutc
      I g hg hg₁ ψ hψ hK hSym hOff mask hm hm₁ F F' u du z₂ residual hc hEll hdu hduc hF hF' hLedger
  let Lset := K ∪ (K + K)
  let hLc := hK.union (hK.add hK)
  let R₀ := rootBandRealVelocity Lset hLc force
  have hR₀Read : ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, cut (chart x) ≠ 0 →
      rootPacketRealProjection (force t) x = complexAffineVelocity (R₀ (chart x, t)) := by
    unfold R₀ rootBandRealVelocity
    filter_upwards [hTime] with t ht
    exact (ae_rootPacketRealProjection_eq_rootBandRealEvaluation hLc (hForceBand t ht)).mono (fun _ he _ => he)
  have hForces : ∀ᵐ t ∂μ, neg (force t) = neg (ownedForce t) := by
    filter_upwards [hForce, hOwned] with t h₀ h₁
    exact h₀.trans h₁.symm
  have hWork := integral_affineCutoffWork_congr_of_same_negativeForce hab (s := 3) (by norm_num)
    cut F w R₀ R force ownedForce hForces hR₀Read hOwnedRead
  obtain ⟨_, _, hBand, _⟩ := exists_orderTwo_realAffineProjected_finiteRootVelocity
    I g hg hg₁ ψ hψ hK hSym hOff mask hm hm₁ F u
  have hW : ContinuousOn W J := fun t ht => (hdu t ht).continuousWithinAt
  have hFInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  let v : Velocity := fun z => affineSharp (F z.2) (w z)
  have hFluxBound := affineCutoffBoundaryWork_interval_le_of_radialGradient_budget_of_continuousOn
    (ν := ν) hab hχ hχb hd hχd hRadius hK W hW (fun t => (hBand t).1) F hFInv hE hM hL hc
    S P p hp hEll hP hpRead (Eventually.of_forall fun t => (hBand t).2.1)
    hEnergy hGrad hInvBound hA (hTime.mono hStress)
  change affineCutoffEnergy cut F w b + ν * _ = affineCutoffEnergy cut F w a +
    (∫ t in a..b, ∫ x, cut x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R₀ (x, t))) +
    (∫ t in a..b, ∫ x, affineCutoffBoundaryWork cut F w v p ν 1 (x, t)) at hBalance
  rw [hBalance, hWork]
  exact add_le_add_right ((le_abs_self _).trans hFluxBound) _

#print axioms affineCutoffBoundaryWork_interval_le_of_radialGradient_budget_of_continuousOn
#print axioms affineCutoffEnergy_le_of_realAffineProjected_finiteRootVelocity

end NavierStokes
