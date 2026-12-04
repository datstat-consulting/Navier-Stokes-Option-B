import AffineStripFourierDissipation
import RootCompactBandGradientTime
import RootRecoveredPressureDissipation
import RootVelocitySpacetimeBudget

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 2200000 in
/-- All three terms in the physical cutoff boundary work have a common
    inverse-radius estimate from the same velocity's energy, dissipation
    and recovered pressure. Its coefficient is independent of the band. -/
theorem affineCutoffBoundaryWork_interval_le_of_radialGradient_budget
    {a b ν γ : ℝ} (hab : a ≤ b) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ x, |χ x| ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ d)
    {K : Set V} (hK : IsCompact K) (u : ℝ → Packet) (hu : ContinuousOn u (Icc a b))
    (hBand : ∀ t, u t ∈ packetFourierBand K)
    (F : ℝ → Space ≃L[ℝ] Space) (hF : Continuous (fun t => (F t).symm.toContinuousLinearMap))
    {E B M L c : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M) (hL : 0 ≤ L) (hc : 0 < c)
    (S : ℝ → Stress) (p : Pressure) (hp : ContinuousOn p (univ ×ˢ Icc a b))
    (hEll : ∀ t ξ, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2) :
    let τ := (volume : Measure ℝ).restrict (Ioc a b)
    let w := rootBandRealVelocity K hK u
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    let D (t : ℝ) := (affineFrameInverseTranspose (F t)).toContinuousLinearMap
    let A (t : ℝ) := (D t).adjoint.comp (D t)
    let P (t : ℝ) := rootRecoveredStressPressure (F t) hc (hEll t) (S t)
    let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * B)
    let C := max 1 ‖spatialTranspose‖ * M
    let W₃ := (ENNReal.ofReal (Real.sqrt (E * U)) * (τ univ) ^ (1 / 12 : ℝ)).toReal
    let W₂ := (ENNReal.ofReal E * (τ univ) ^ (1 / 2 : ℝ)).toReal
    let U₄ := (ENNReal.ofReal E * (τ univ) ^ (1 / 4 : ℝ)).toReal
    let P₄₃ := c⁻¹ * (L * (L * (Real.sqrt (E * U) * U)))
    let G₂ := ‖spatialGradientTensorEquiv.symm.toContinuousLinearMap‖ * Real.sqrt B
    (∀ᵐ t ∂τ, rootPacketRealProjection (u t) = u t) →
    (∀ᵐ t ∂τ, ‖u t‖ ≤ E) →
    Integrable (fun t => ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) τ →
    ((∫ t, (∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) ∂τ) ≤ B) →
    (∀ᵐ t ∂τ, ‖(F t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ᵐ t ∂τ, ‖A t‖ ≤ L) →
    (∀ᵐ t ∂τ, (velocityPressureStressL1 (u t) ((A t).compLpL 2 vol (u t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) →
    ∀ {R : ℝ}, 0 < R →
      |∫ t in a..b, ∫ x, affineCutoffBoundaryWork (scaledCutoff R χ) F w v p ν γ (x, t)| ≤
        (2 * (R⁻¹ * d)) *
          (((3 / 2 : ℝ) * C ^ 2) * ((C ^ 2 * W₃) * W₃ ^ 2) +
            (|γ| * C ^ 2) * (U₄ * P₄₃) + (9 * |ν| * C ^ 4) * (W₂ * G₂)) := by
  intro τ w v D A P U C W₃ W₂ U₄ P₄₃ G₂ hReal hEnergy hInt hGrad hInv hA hS hPrep R hR
  let μ := (volume : Measure Space).prod τ
  letI : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  letI : ENNReal.HolderConjugate 4 (4 / 3) := rootHolderConjugate_four_fourThirds
  have hTime : ContinuousOn u (Ioc a b) := hu.mono Ioc_subset_Icc_self
  have hUM : AEStronglyMeasurable u τ := hTime.aestronglyMeasurable measurableSet_Ioc
  have hWc : ContinuousOn w (univ ×ˢ Icc a b) := continuousOn_rootBandRealVelocity hK hu
  have hWsp : ContinuousOn (spatialFDeriv w) (univ ×ˢ Icc a b) := by
    exact (rootBandRealVelocity_spatialJets_on_strip hK u hu (fun t _ => hBand t) F hF.continuousOn).2.1
  have hMeasure : μ = ((volume : Measure Space).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioc a b) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hMeas {H : Type} [NormedAddCommGroup H] [SecondCountableTopology H]
      {f : Spacetime → H} (hf : ContinuousOn f (univ ×ˢ Icc a b)) : AEStronglyMeasurable f μ := by
    rw [hMeasure]
    exact (hf.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc)
  have hWRep : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, u t x = complexAffineVelocity (w (chart x, t)) := by
    filter_upwards [hReal] with t ht
    have hRe := coeFn_rootPacketRealProjection (u t)
    rw [ht] at hRe
    filter_upwards [hRe, ae_rootBandRealEvaluation hK (hBand t)] with x hx hy
    exact hx.trans (congrArg complexAffineVelocity hy)
  have hWm : AEStronglyMeasurable w ((volume : Measure Space).prod τ) :=
    hMeas (H := Space) (f := w) hWc
  obtain ⟨hw₃, hw₃c, hw₂, hw₂c, hu₄, hu₄c⟩ :=
    memLp_and_eLpNorm_rootVelocity_on_product_of_radialGradient hK u w hUM hWm
      (Eventually.of_forall hBand) hWRep hE hEnergy hInt hGrad
  obtain ⟨hP, hPc⟩ :=
    memLp_and_eLpNorm_rootRecoveredPressure_of_radialGradient hK u hUM hBand hE hEnergy hInt hGrad F hF
      hc hL S hA hS hEll
  have hFM : AEStronglyMeasurable (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) μ :=
    (hF.comp continuous_snd).aestronglyMeasurable
  have hInvμ : ∀ᵐ z : Spacetime ∂μ, ‖(F z.2).symm.toContinuousLinearMap‖ ≤ M :=
    Measure.quasiMeasurePreserving_snd.ae hInv
  obtain ⟨hv₃, hv₃c⟩ := memLp_and_eLpNorm_affineSharp_le_of_frame_bound hM hFM hInvμ hw₃
  let g (z : Spacetime) := spatialGradientTensor (spatialFDeriv w z)
  let G := spatialGradientTensorEquiv.symm.toContinuousLinearMap
  have hG (z : Spacetime) : G (g z) = spatialFDeriv w z :=
    spatialGradientTensorEquiv.symm_apply_apply _
  obtain ⟨_, _, Q, _, hQ⟩ := exists_radialFourierGradient_operator hK
  have hCoordinate (t : ℝ) : MemLp (radialFourierGradient (u t)) 2 vol :=
    (Lp.memLp (Q (u t))).ae_eq (hQ _ (hBand t))
  obtain ⟨hg, hgEq⟩ := memLp_and_integral_rootBandRealVelocity_gradient_eq_radialFourierGradient
    hK u hu (fun t _ => hBand t) hReal
    (Eventually.of_forall hCoordinate) hInt
  have hDmem : MemLp (spatialFDeriv w) 2 μ := (G.comp_memLp' hg).ae_eq (Eventually.of_forall hG)
  have hgNorm : (eLpNorm g 2 μ).toReal ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    rw [← Lp.norm_toLp g hg, ← integral_sq_norm_lp_eq (hg.toLp g)]
    exact (integral_congr_ae (hg.coeFn_toLp.mono fun _ ht => congrArg (fun x => ‖x‖ ^ 2) ht)).trans_le
      (hgEq.trans_le hGrad)
  have hDNorm : (eLpNorm (spatialFDeriv w) 2 μ).toReal ≤ G₂ := by
    have hbnd : ∀ᵐ z ∂μ, ‖spatialFDeriv w z‖ ≤ ‖(‖G‖ • g) z‖ := Eventually.of_forall fun z => by
      simpa only [hG z, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg G)] using G.le_opNorm (g z)
    have h := ENNReal.toReal_mono (hg.const_smul ‖G‖).eLpNorm_ne_top (eLpNorm_mono_ae (p := 2) hbnd)
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg G),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg G)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hgNorm (norm_nonneg G))
  have hFinite {X r : ℝ} (hr : 0 ≤ r) : ENNReal.ofReal X * (τ univ) ^ r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top τ univ))
  have h3 : (eLpNorm w 3 μ).toReal ≤ W₃ := ENNReal.toReal_mono (hFinite (by norm_num)) hw₃c
  have h2 : (eLpNorm w 2 μ).toReal ≤ W₂ := ENNReal.toReal_mono (hFinite (by norm_num)) hw₂c
  have h4 : (eLpNorm u 4 τ).toReal ≤ U₄ := ENNReal.toReal_mono (hFinite (by norm_num)) hu₄c
  have hv : (eLpNorm v 3 μ).toReal ≤ C ^ 2 * W₃ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw₃.eLpNorm_ne_top) hv₃c
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg C)] at h
    exact h.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg C))
  have hVC : ContinuousOn v (univ ×ˢ Icc a b) := by
    have hA₀ : Continuous (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) := hF.comp continuous_snd
    exact (hA₀.clm_comp (spatialTranspose.continuous.comp hA₀)).continuousOn.clm_apply hWc
  have hχR : ContDiff ℝ ∞ (scaledCutoff R χ) := hχ.comp (R⁻¹ • ContinuousLinearMap.id ℝ Space).contDiff
  have hFlux := continuousOn_affineCutoffBoundaryWork hχR
    hF.continuousOn hWc hWsp hVC hp (ν := ν) (γ := γ)
  refine (affineCutoffBoundaryWork_interval_le_of_mixedTimePressure hab
    (hχ.differentiable (by simp)) hχb hd hR hχd (q := 4) (r := 4 / 3) hM
    hu₄ hP hWRep hPrep hFM hInvμ hw₃ hv₃ hw₂ hDmem (hMeas (H := ℝ) hp) (hMeas (H := ℝ) hFlux)).trans ?_
  gcongr

#print axioms affineCutoffBoundaryWork_interval_le_of_radialGradient_budget

end NavierStokes
