import RootBandRealVelocityRegularity
import AffineBandlimitedFirstDerivative
import AffineBesselLeray
import PeriodicAffineComplexPressureTest

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem realValue_affineFrameInverseTranspose (F : Space ≃L[ℝ] Space) (v : C³) :
    complexPacketRealVelocity (affineFrameInverseTranspose F v) =
      spatialTranspose F.symm.toContinuousLinearMap (complexPacketRealVelocity v) := by
  let r := complexPacketRealVelocity v
  let s (i : Fin 3) := (v i).im
  have hv : v = complexAffineVelocity r + Complex.I • complexAffineVelocity s := by
    apply PiLp.ext
    intro i
    change v i = ((v i).re : ℂ) + Complex.I * ((v i).im : ℂ)
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have h := congrArg (affineFrameInverseTranspose F) hv
  rw [map_add, map_smul, affineFrameInverseTranspose_apply_real, affineFrameInverseTranspose_apply_real] at h
  rw [h]
  funext i
  change ((spatialTranspose F.symm.toContinuousLinearMap r i : ℂ) +
    Complex.I * (spatialTranspose F.symm.toContinuousLinearMap s i : ℂ)).re =
      spatialTranspose F.symm.toContinuousLinearMap r i
  simp [Complex.add_re, Complex.mul_re]

set_option maxHeartbeats 3000000 in
/-- A compact-band affine Leray fixed point has zero physical divergence
    after raising its index with the same frame. The equality holds
    pointwise for the canonical real Fourier reconstruction. -/
theorem spatialDivergence_affineSharp_rootBandRealEvaluation_eq_zero
    (F : Space ≃L[ℝ] Space) {K : Set V} (hK : IsCompact K) {u : Packet}
    (hu : u ∈ packetFourierBand K)
    (hLeray : affinePhysicalLeray (affineFrameInverseTranspose F) u = u) (x : Space) :
    spatialDivergence (fun y => affineSharp F (rootBandRealEvaluation K hK y u)) x = 0 := by
  let D := affineFrameInverseTranspose F
  let U : Packet := 𝓕 u
  let g (ξ : V) := U (-ξ)
  let B := (affineSharp F).comp complexPacketRealVelocity
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hU : Integrable (U : V → C³) vol := integrable_of_compact_spectrum hK U hu
  have hg : Integrable g vol := (volume : Measure V).measurePreserving_neg.integrable_comp_of_integrable hU
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp hK.isBounded
  have hSupp : ∀ᵐ ξ ∂vol, r < ‖ξ‖ → g ξ = 0 := by
    have h := (volume : Measure V).measurePreserving_neg.quasiMeasurePreserving.ae hu
    filter_upwards [h] with ξ hξ hlarge
    apply hξ
    intro hmem
    have hnorm : ‖-ξ‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hr hmem
    exact (not_le_of_gt hlarge) (by simpa only [norm_neg] using hnorm)
  have hMoment : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) vol := by
    refine (hg.norm.const_mul r).mono'
      (continuous_norm.aestronglyMeasurable.mul hg.aestronglyMeasurable.norm) ?_
    filter_upwards [hSupp] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases h : ‖ξ‖ ≤ r
    · exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    · simp [hξ (lt_of_not_ge h)]
  have hInv : (𝓕⁻ U : Packet) = u := (Lp.fourierTransformₗᵢ V C³).symm_apply_apply u
  have hAE := ae_inverseFourierLp_eq_integral_of_integrable U hU
  rw [hInv, Real.fourierInv_eq_fourier_comp_neg] at hAE
  have hRe : (fun y : V => complexPacketRealVelocity (𝓕 g y)) =
      (fun y : V => rootBandRealEvaluation K hK (chart y) u) := by
    have hleft : Continuous (fun y : V => complexPacketRealVelocity (𝓕 g y)) :=
      complexPacketRealVelocity.continuous.comp (Real.differentiable_fourier hg hMoment).continuous
    have hright : Continuous (fun y : V => rootBandRealEvaluation K hK (chart y) u) :=
      (contDiff_rootBandRealEvaluation K hK u).continuous.comp chart.continuous
    refine (hleft.ae_eq_iff_eq vol hright).mp ?_
    filter_upwards [hAE, ae_rootBandRealEvaluation hK hu] with y hy hreal
    exact (congrArg complexPacketRealVelocity hy.symm).trans hreal
  have hPhysical : (fun y => affineSharp F (rootBandRealEvaluation K hK y u)) =
      fun y => B (𝓕 g (chart.symm y)) := by
    funext y
    have hy := congrFun hRe (chart.symm y)
    rw [chart.apply_symm_apply] at hy
    exact congrArg (affineSharp F) hy.symm
  let k := VectorFourier.fourierSMulRight (innerSL ℝ) g
  let A : V →L[ℝ] C³ := 𝓕 k (chart.symm x)
  have hd : HasFDerivAt (fun y => B (𝓕 g (chart.symm y)))
      (B.comp (A.comp chart.symm.toContinuousLinearMap)) x :=
    B.hasFDerivAt.comp x ((Real.hasFDerivAt_fourier hg hMoment (chart.symm x)).comp x chart.symm.hasFDerivAt)
  have hBasis (j : Fin 3) : chart.symm (basis j) = e j := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hCoord (j : Fin 3) : coordinateDerivative j (fun y => B (𝓕 g (chart.symm y)) j) x =
      B (A (e j)) j := by
    let π : Space →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have h := π.hasFDerivAt.comp x hd
    change fderiv ℝ (π ∘ fun y => B (𝓕 g (chart.symm y))) x (basis j) = B (A (e j)) j
    rw [h.fderiv]
    change B (A (chart.symm (basis j))) j = B (A (e j)) j
    rw [hBasis]
  let T : (V →L[ℝ] C³) →L[ℝ] ℝ := ∑ j : Fin 3,
    ((ContinuousLinearMap.proj j).comp B).comp (ContinuousLinearMap.apply ℝ C³ (e j))
  have hTrace (L : V →L[ℝ] C³) : T L = ∑ j, B (L (e j)) j := by
    simp [T, ContinuousLinearMap.sum_apply]
  rw [hPhysical, spatialDivergence]
  simp_rw [hCoord]
  rw [← hTrace]
  let χ (ξ : V) : Circle := 𝐞 (-⟪ξ, chart.symm x⟫_ℝ)
  let J (ξ : V) : V →L[ℝ] C³ := χ ξ • k ξ
  have hχ : Continuous χ := Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
  have hKMeas : AEStronglyMeasurable k vol := hg.aestronglyMeasurable.fourierSMulRight
  have hJ : Integrable J vol := by
    refine (hMoment.const_mul (2 * Real.pi * ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖)).mono'
      (hχ.aestronglyMeasurable.smul hKMeas) ?_
    filter_upwards with ξ
    change ‖χ ξ • k ξ‖ ≤ _
    rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    exact (VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) g ξ).trans_eq (mul_assoc _ _ _)
  change T (𝓕 k (chart.symm x)) = 0
  rw [Real.fourier_eq]
  change T (∫ ξ, J ξ) = 0
  rw [← T.integral_comp_comm hJ]
  have hUFixed : affineBesselLerayCoordinate D U = U := by
    have h := congrArg (fun v : Packet => (𝓕 v : Packet)) hLeray
    change (𝓕 (affinePhysicalLeray D u) : Packet) = 𝓕 u at h
    rwa [fourier_affinePhysicalLeray] at h
  have hSol : ∀ᵐ ξ ∂vol, ⟪D (affineFrequencyCovector ξ), D (U ξ)⟫_ℂ = 0 := by
    have h := coeFn_affineBesselLerayCoordinate D U
    rw [hUFixed] at h
    filter_upwards [h] with ξ hξ
    rw [hξ, affineBesselLeraySymbol_solenoidal]
  have hFreqNeg (ξ : V) : affineFrequencyCovector (-ξ) = -affineFrequencyCovector ξ := by
    apply PiLp.ext
    intro j
    exact Complex.ofReal_neg (ξ j)
  have hSolNeg : ∀ᵐ ξ ∂vol, ⟪D (affineFrequencyCovector ξ), D (g ξ)⟫_ℂ = 0 := by
    filter_upwards [(volume : Measure V).measurePreserving_neg.quasiMeasurePreserving.ae hSol] with ξ hξ
    change ⟪D (affineFrequencyCovector (-ξ)), D (g ξ)⟫_ℂ = 0 at hξ
    rwa [hFreqNeg, map_neg, inner_neg_left, neg_eq_zero] at hξ
  calc
    _ = ∫ _ : V, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hSolNeg] with ξ hξ
      let q : C³ := (χ ξ : ℂ) • (-(2 * (Real.pi : ℂ) * Complex.I) • g ξ)
      have happ (j : Fin 3) : J ξ (e j) = ξ j • q := by
        have he : ⟪ξ, e j⟫_ℝ = ξ j :=
          (real_inner_comm _ _).trans (((e).repr_apply_apply ξ j).symm.trans
            (EuclideanSpace.basisFun_repr (Fin 3) ℝ ξ j))
        change (χ ξ • VectorFourier.fourierSMulRight (innerSL ℝ) g ξ) (e j) = _
        rw [Circle.smul_def, ContinuousLinearMap.smul_apply, VectorFourier.fourierSMulRight_apply]
        change (χ ξ : ℂ) • (-(2 * (Real.pi : ℂ) * Complex.I) • (⟪ξ, e j⟫_ℝ • g ξ)) = _
        rw [he]
        rw [smul_comm (-(2 * (Real.pi : ℂ) * Complex.I)) (ξ j), smul_comm (χ ξ : ℂ) (ξ j)]
      change T (J ξ) = 0
      rw [hTrace]
      simp_rw [happ, map_smul, Pi.smul_apply, smul_eq_mul]
      change dotVelocity (chart ξ) (affineSharp F (complexPacketRealVelocity q)) = 0
      rw [affineSharp, ContinuousLinearMap.comp_apply, ← dotVelocity_spatialTranspose]
      rw [← realValue_affineFrameInverseTranspose F q]
      calc
        _ = dotVelocity (complexPacketRealVelocity (D q)) (spatialTranspose F.symm.toContinuousLinearMap (chart ξ)) := by
          simp only [dotVelocity, mul_comm, D]
        _ = (⟪D (affineFrequencyCovector ξ), D q⟫_ℂ).re := by
          rw [show D (affineFrequencyCovector ξ) =
            complexAffineVelocity (spatialTranspose F.symm.toContinuousLinearMap (chart ξ)) from
              affineFrameInverseTranspose_apply_real F (chart ξ)]
          exact (re_inner_complexAffineVelocity_left _ _).symm
        _ = 0 := by simp only [q, map_smul, inner_smul_right, hξ, mul_zero, Complex.zero_re]
    _ = 0 := integral_zero _ _

end NavierStokes
