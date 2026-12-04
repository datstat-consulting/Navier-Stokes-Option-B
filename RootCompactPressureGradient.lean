import RootPacketRealProjection
import AffineBandlimitedRegularity
import AffineBesselLeray
import RootPoissonPressurePacketPath

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "PressurePacket" => Lp ℂ 2 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private noncomputable abbrev κ : ℂ := 2 * Real.pi * Complex.I

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private theorem compactPressureFrequency_norm (ξ : V) : ‖affineFrequencyCovector ξ‖ = ‖ξ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a : ℝ => a ^ 2) (Complex.norm_real (ξ i))

private theorem compactPressureFrequency_continuous : Continuous affineFrequencyCovector := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).symm
  exact e.continuous.comp (continuous_pi fun i => Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)

set_option maxHeartbeats 750000 in
/-- Compact scalar Fourier support makes the full pressure gradient a
    spatial `L²` packet. Its symbol is the actual spatial derivative, and
    its real projection agrees with the gradient of the physical slice. -/
theorem exists_compactPressureSpatialGradientPacket
    {K : Set V} (hK : IsCompact K) (P : PressurePacket)
    (hBand : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 P : PressurePacket) ξ = 0)
    (p : Pressure) (t : ℝ) (hp : Continuous (fun x : Space => p (x, t)))
    (hRep : ∀ᵐ x ∂vol, p (chart x, t) = (P x).re) :
    ∃ G ∈ packetFourierBand K,
      (∀ᵐ ξ ∂vol, (𝓕 G : Packet) ξ = (κ * (𝓕 P : PressurePacket) ξ) • affineFrequencyCovector ξ) ∧
      ∀ᵐ x ∂vol, rootPacketRealProjection G x = complexAffineVelocity (spatialPressureGradient p (chart x, t)) := by
  let H : PressurePacket := 𝓕 P
  let D (ξ : V) : C³ := (κ * H ξ) • affineFrequencyCovector ξ
  let hn := (volume : Measure V).measurePreserving_neg
  let g (ξ : V) := H (-ξ)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp hK.isBounded
  let r := max R 0
  have hr : 0 ≤ r := le_max_right _ _
  have hRadius (ξ : V) (hξ : ξ ∈ K) : ‖ξ‖ ≤ r := by
    have h := (Metric.closedBall_subset_closedBall (le_max_left R (0 : ℝ))) (hR hξ)
    simpa only [Metric.mem_closedBall, dist_zero_right] using h
  have hH : Integrable (H : V → ℂ) vol := integrable_of_compact_spectrum hK H hBand
  have hg : Integrable g vol := hn.integrable_comp_of_integrable hH
  have hMoment : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) vol := by
    refine (hg.norm.const_mul r).mono'
      (continuous_norm.aestronglyMeasurable.mul hg.aestronglyMeasurable.norm) ?_
    filter_upwards [hn.quasiMeasurePreserving.ae hBand] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases h : -ξ ∈ K
    · exact mul_le_mul_of_nonneg_right (by simpa only [norm_neg] using hRadius (-ξ) h) (norm_nonneg _)
    · change -ξ ∉ K → g ξ = 0 at hξ
      simp [hξ h]
  have hDmeas : AEStronglyMeasurable D vol :=
    ((Lp.aestronglyMeasurable H).const_mul κ).smul compactPressureFrequency_continuous.aestronglyMeasurable
  let C := ‖κ‖ * r
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hr
  have hD : MemLp D 2 vol := by
    apply ((Lp.memLp H).norm.const_smul C).of_le hDmeas
    filter_upwards [hBand] with ξ hξ
    change ‖(κ * H ξ) • affineFrequencyCovector ξ‖ ≤ ‖C * ‖H ξ‖‖
    rw [norm_smul, norm_mul, compactPressureFrequency_norm, Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    by_cases h : ξ ∈ K
    · calc
        _ ≤ (‖κ‖ * ‖H ξ‖) * r := mul_le_mul_of_nonneg_left (hRadius ξ h) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by dsimp only [C]; ring
    · simp [show H ξ = 0 from hξ h]
  let T : Packet := hD.toLp D
  let G : Packet := 𝓕⁻ T
  have hF : (𝓕 G : Packet) = T := (Lp.fourierTransformₗᵢ V C³).apply_symm_apply T
  have hT : ∀ᵐ ξ ∂vol, T ξ = D ξ := hD.coeFn_toLp
  have hTG : ∀ᵐ ξ ∂vol, ξ ∉ K → T ξ = 0 := by
    filter_upwards [hT, hBand] with ξ hξ hs hout
    rw [hξ]
    change (κ * H ξ) • affineFrequencyCovector ξ = 0
    rw [show H ξ = 0 from hs hout, mul_zero, zero_smul]
  have hTInt : Integrable (T : V → C³) vol := integrable_of_compact_spectrum hK T hTG
  have hPRep := ae_inverseFourierLp_eq_integral_of_integrable H hH
  rw [show (𝓕⁻ H : PressurePacket) = P from (Lp.fourierTransformₗᵢ V ℂ).symm_apply_apply P,
    Real.fourierInv_eq_fourier_comp_neg] at hPRep
  have hPre : (fun y : V => p (chart y, t)) = fun y => (𝓕 g y).re := by
    refine ((hp.comp chart.continuous).ae_eq_iff_eq vol
      (Complex.continuous_re.comp (Real.differentiable_fourier hg hMoment).continuous)).mp ?_
    filter_upwards [hRep, hPRep] with y hy hFourier
    exact hy.trans (congrArg Complex.re hFourier)
  have hPphys : (fun x : Space => p (x, t)) = fun x => (𝓕 g (chart.symm x)).re := by
    funext x
    simpa only [chart.apply_symm_apply] using congrFun hPre (chart.symm x)
  let k := VectorFourier.fourierSMulRight (innerSL ℝ) g
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hGrad (x : V) (i : Fin 3) : spatialPressureGradient p (chart x, t) i = (𝓕 k x (e i)).re := by
    have hd : HasFDerivAt (fun y : Space => (𝓕 g (chart.symm y)).re)
        (Complex.reCLM.comp ((𝓕 k x).comp chart.symm.toContinuousLinearMap)) (chart x) := by
      have hgDeriv := Real.hasFDerivAt_fourier hg hMoment (chart.symm (chart x))
      rw [chart.symm_apply_apply] at hgDeriv
      exact Complex.reCLM.hasFDerivAt.comp _ (hgDeriv.comp _ chart.symm.hasFDerivAt)
    change fderiv ℝ (fun y : Space => p (y, t)) (chart x) (basis i) = _
    rw [hPphys, hd.fderiv]
    change (𝓕 k x (chart.symm (basis i))).re = _
    have he : chart.symm (basis i) = e i := by rw [EuclideanSpace.basisFun_apply]; rfl
    rw [he]
  have hGradientIntegral (x : V) (i : Fin 3) :
      𝓕 k x (e i) = (𝓕⁻ (T : V → C³)) x i := by
    let a (ξ : V) : Circle := 𝐞 (-⟪ξ, x⟫_ℝ)
    have ha : Continuous a := Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
    have hKI : Integrable (fun ξ => a ξ • k ξ) vol := by
      refine (hMoment.const_mul (2 * Real.pi * ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖)).mono'
        (ha.aestronglyMeasurable.smul hg.aestronglyMeasurable.fourierSMulRight) ?_
      filter_upwards with ξ
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
      exact (VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) g ξ).trans_eq (mul_assoc _ _ _)
    have hTI : Integrable (fun ξ => a ξ • T (-ξ)) vol := by
      change Integrable (fun ξ => (a ξ : ℂ) • T (-ξ)) vol
      exact (hn.integrable_comp_of_integrable hTInt).bdd_smul 1
        (continuous_subtype_val.comp ha).aestronglyMeasurable (Eventually.of_forall fun ξ => (Circle.norm_coe (a ξ)).le)
    rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourier_eq, Real.fourier_eq]
    let L : C³ →L[ℂ] ℂ := EuclideanSpace.proj i
    change (∫ ξ, a ξ • k ξ) (e i) = L (∫ ξ, a ξ • T (-ξ))
    rw [ContinuousLinearMap.integral_apply hKI, ← L.integral_comp_comm hTI]
    apply integral_congr_ae
    filter_upwards [hn.quasiMeasurePreserving.ae hT] with ξ hξ
    have he : ⟪ξ, e i⟫_ℝ = ξ i := (real_inner_comm _ _).trans (((e).repr_apply_apply ξ i).symm.trans
      (EuclideanSpace.basisFun_repr (Fin 3) ℝ ξ i))
    change (a ξ • k ξ) (e i) = L (a ξ • T (-ξ))
    change T (-ξ) = D (-ξ) at hξ
    rw [hξ, Circle.smul_def, ContinuousLinearMap.smul_apply, VectorFourier.fourierSMulRight_apply]
    change (a ξ : ℂ) * (-κ * (⟪ξ, e i⟫_ℝ • g ξ)) = (a ξ : ℂ) * ((κ * g ξ) * (↑(-(ξ i)) : ℂ))
    rw [he, Complex.real_smul, Complex.ofReal_neg]
    ring
  have hGrep := ae_inverseFourierLp_eq_integral_of_integrable T hTInt
  refine ⟨G, ?_, ?_, ?_⟩
  · change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 G : Packet) ξ = 0
    rw [hF]
    exact hTG
  · rw [hF]
    exact hT
  · filter_upwards [hGrep, coeFn_rootPacketRealProjection G] with x hGx hRx
    rw [hRx]
    apply PiLp.ext
    intro i
    change ((G x i).re : ℂ) = (spatialPressureGradient p (chart x, t) i : ℂ)
    change G x = (𝓕⁻ (T : V → C³)) x at hGx
    rw [hGx, hGrad, ← hGradientIntegral]

/-- The projected convection coordinate splits into the raw divergence
    and the gradient of the same recovered scalar pressure used in the
    cutoff energy. The output symbol may include its low frequencies. -/
theorem exists_rootRecoveredPressureGradient_eq_projectedStress
    (F : Space ≃L[ℝ] Space) {c : ℝ} (hc : 0 < c)
    (hA : ∀ ξ : V, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    {K : Set V} (hK : IsCompact K) (S : Stress)
    (hS : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 S : Stress) ξ = 0)
    (p : Pressure) (t : ℝ) (hp : Continuous (fun x : Space => p (x, t)))
    (hRep : ∀ᵐ x ∂vol, p (chart x, t) = (rootRecoveredStressPressure F hc hA S x).re)
    {s : ℝ} (hs : 1 ≤ s) (m : V → ℝ) (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ 1) :
    ∃ G ∈ packetFourierBand K,
      (∀ᵐ x ∂vol, rootPacketRealProjection G x = complexAffineVelocity (spatialPressureGradient p (chart x, t))) ∧
      ∀ᵐ ξ ∂vol,
        rootVectorFrequencyMultiplier m hm hb (affineBesselStressDivergence (affineFrameInverseTranspose F) s hs S) ξ =
          (m ξ : ℂ) • ((annularSobolevWeight (-s) ξ : ℂ) • rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ) +
            negativeBesselSnapshot s (zero_le_one.trans hs) G ξ) := by
  let P := rootRecoveredStressPressure F hc hA S
  obtain ⟨G, hG, hSymbol, hPhysical⟩ := exists_compactPressureSpatialGradientPacket hK P
    (ae_fourier_rootRecoveredStressPressure_off_stressBand F hc hA S hS) p t hp hRep
  refine ⟨G, hG, hPhysical, ?_⟩
  filter_upwards [ae_rootProjectedStressDivergence_eq_raisedPressure F hc hA hs S m hm hb,
    hSymbol, represents_negativeBesselSnapshot s (zero_le_one.trans hs) G] with ξ hProj hFourier hWeight
  have hGCoord : negativeBesselSnapshot s (zero_le_one.trans hs) G ξ =
      (annularSobolevWeight (-s) ξ : ℂ) • ((κ * (𝓕 P : PressurePacket) ξ) • affineFrequencyCovector ξ) := by
    change negativeBesselSnapshot s (zero_le_one.trans hs) G ξ =
      (annularSobolevWeight (-s) ξ : ℝ) • (𝓕 G : Packet) ξ at hWeight
    rw [hWeight, hFourier]
    apply PiLp.ext
    intro j
    exact Complex.real_smul
  rw [hProj, hGCoord, smul_add]
  rfl

end NavierStokes
