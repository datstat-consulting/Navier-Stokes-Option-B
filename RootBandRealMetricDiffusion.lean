import RootCompactBandSpatialEvaluation
import RootBandRealVelocityRegularity
import RootPacketRealProjection
import AffineBandDiffusionCancellation

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private theorem bandSpatialValue_eq_inverseSpectrum {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K) :
    bandSpatialValue K hK u = 𝓕⁻ ((𝓕 u : Packet) : V → C³) := by
  let H : Packet := 𝓕 u
  have hi : Integrable (H : V → C³) := integrable_of_compact_spectrum hK H hu
  have hC : Continuous (𝓕⁻ (H : V → C³)) := by
    have hB : Continuous (fun z : V × V => ((-innerₗ V) z.1) z.2) := by
      simpa only [LinearMap.neg_apply, innerₗ_apply_apply] using
        (continuous_inner.neg : Continuous (fun z : V × V => -⟪z.1, z.2⟫_ℝ))
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hB hi
  have hRep := ae_inverseFourierLp_eq_integral_of_integrable H hi
  rw [show (𝓕⁻ H : Packet) = u from (Lp.fourierTransformₗᵢ V C³).symm_apply_apply u] at hRep
  refine ((contDiff_bandSpatialValue hK hu).continuous.ae_eq_iff_eq vol hC).mp ?_
  exact (ae_bandReconstruction_fourier_eq hK u hu).trans hRep

set_option maxHeartbeats 1800000 in
/-- The affine trace of the Hessian of a Fourier integral is the Fourier
    integral of the same scalar diffusion symbol used on the packets. -/
private theorem metricHessianTrace_fourier
    (A : V ≃L[ℝ] V) (g : V → C³) (hg : AEStronglyMeasurable g vol)
    (hMoment : ∀ n : ℕ, Integrable (fun ξ => ‖ξ‖ ^ n * ‖g ξ‖) vol) (x : V) :
    (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (𝓕 g)) x (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i))) =
      𝓕 (fun ξ => affineMetricDiffusionSymbol A ξ • g ξ) x := by
  let d (i : Fin 3) := A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)
  let M := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) C³
  let T : M →L[ℝ] C³ := ∑ i : Fin 3,
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V) C³ (fun _ => d i)
  let k (ξ : V) := VectorFourier.fourierPowSMulRight (innerSL ℝ) g ξ 2
  let χ (ξ : V) : Circle := 𝐞 (-⟪ξ, x⟫_ℝ)
  let J (ξ : V) : M := χ ξ • k ξ
  have hT (m : M) : T m = ∑ i : Fin 3, m (fun _ => d i) := by
    simp only [T, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hk : Integrable k vol :=
    VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hMoment 2) hg
  have hχ : Continuous χ := Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
  have hJ : Integrable J vol := by
    change Integrable (fun ξ => (χ ξ : ℂ) • k ξ) vol
    exact hk.bdd_smul 1 (continuous_subtype_val.comp hχ).aestronglyMeasurable
      (Eventually.of_forall fun ξ => (Circle.norm_coe (χ ξ)).le)
  have hFourier : iteratedFDeriv ℝ 2 (𝓕 g) = 𝓕 k :=
    Real.iteratedFDeriv_fourier (N := 2) (fun n _ => hMoment n) hg (by norm_num)
  have hSquare : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 = ((-((2 * Real.pi) ^ 2) : ℝ) : ℂ) := by
    calc
      _ = (2 * (Real.pi : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq, mul_neg_one]; push_cast; ring
  have hKval (ξ : V) (i : Fin 3) :
      k ξ (fun _ => d i) = (-((2 * Real.pi) ^ 2) * ⟪ξ, d i⟫_ℝ ^ 2) • g ξ := by
    change VectorFourier.fourierPowSMulRight (innerSL ℝ) g ξ 2 (fun _ => d i) = _
    rw [VectorFourier.fourierPowSMulRight_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hSquare]
    apply PiLp.ext
    intro j
    let a := -((2 * Real.pi) ^ 2)
    let b := ⟪ξ, d i⟫_ℝ ^ 2
    change (a : ℂ) * (b • g ξ j) = (a * b) • g ξ j
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  calc
    _ = T (iteratedFDeriv ℝ 2 (𝓕 g) x) := by
      rw [hT]
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedFDeriv_two_apply]
    _ = T (∫ ξ, J ξ) := by rw [hFourier, Real.fourier_eq]
    _ = 𝓕 (fun ξ => affineMetricDiffusionSymbol A ξ • g ξ) x := by
      rw [← T.integral_comp_comm hJ, Real.fourier_eq]
      apply integral_congr_ae
      filter_upwards with ξ
      change T (χ ξ • k ξ) = χ ξ • (affineMetricDiffusionSymbol A ξ • g ξ)
      have hSum : (∑ i : Fin 3, k ξ (fun _ => d i)) = affineMetricDiffusionSymbol A ξ • g ξ := by
        simp only [hKval]
        apply PiLp.ext
        intro j
        let P : C³ →L[ℂ] ℂ := EuclideanSpace.proj j
        let c (i : Fin 3) : ℝ := -((2 * Real.pi) ^ 2) * ⟪ξ, d i⟫_ℝ ^ 2
        have hCoeff : (∑ i : Fin 3, c i) = affineMetricDiffusionSymbol A ξ := by
          dsimp only [c]
          rw [← Finset.mul_sum, affineMetricDiffusionSymbol, neg_mul]
        have hApply (r : ℝ) : P (r • g ξ) = (r : ℂ) * g ξ j := by
          change r • g ξ j = (r : ℂ) * g ξ j
          exact Complex.real_smul
        change P (∑ i : Fin 3, c i • g ξ) = P (affineMetricDiffusionSymbol A ξ • g ξ)
        rw [map_sum]
        simp only [hApply]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hCoeff]
      calc
        T (χ ξ • k ξ) = ∑ i : Fin 3, (χ ξ : ℂ) • (k ξ (fun _ => d i)) := by
          rw [hT]
          exact Finset.sum_congr rfl fun _ _ => rfl
        _ = (χ ξ : ℂ) • (∑ i : Fin 3, k ξ (fun _ => d i)) := (Finset.smul_sum ..).symm
        _ = _ := congrArg (fun v : C³ => (χ ξ : ℂ) • v) hSum

set_option maxHeartbeats 1450000 in
/-- The physical metric diffusion packet represents the Hessian trace of
    the compact-band spatial value, with the same compact input spectrum. -/
theorem bandSpatialValue_affineMetricDiffusion_eq_trace {K : Set V} (hK : IsCompact K)
    (A : V ≃L[ℝ] V) {u z : Packet} (hu : u ∈ packetFourierBand K)
    (hz : RepresentsFourierSobolev 2 u z) :
    let d := affinePhysicalMetricDiffusion A z
    d ∈ packetFourierBand K ∧
    ∀ x, bandSpatialValue K hK d x =
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (bandSpatialValue K hK u)) x
        (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)) (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
  intro d
  let H : Packet := 𝓕 u
  let S : Packet := 𝓕 d
  let g (ξ : V) := H (-ξ)
  have hSym : ∀ᵐ ξ ∂vol, S ξ = affineMetricDiffusionSymbol A ξ • H ξ :=
    ae_fourier_physicalMetricDiffusion A u z hz
  have hBand : d ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → S ξ = 0
    filter_upwards [hSym, hu] with ξ hξ hU hout
    rw [hξ, hU hout]
    apply PiLp.ext
    intro j
    change affineMetricDiffusionSymbol A ξ • (0 : ℂ) = 0
    exact smul_zero _
  refine ⟨hBand, fun x => ?_⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp hK.isBounded
  let hn := (volume : Measure V).measurePreserving_neg
  have hInt : Integrable (H : V → C³) := integrable_of_compact_spectrum hK H hu
  have hg : Integrable g := hn.integrable_comp_of_integrable hInt
  have hMom (n : ℕ) : Integrable (fun ξ => ‖ξ‖ ^ n * ‖g ξ‖) vol := by
    refine (hg.norm.const_mul ((max r 0) ^ n)).mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul hg.aestronglyMeasurable.norm) ?_
    filter_upwards [hn.quasiMeasurePreserving.ae hu] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    by_cases h : -ξ ∈ K
    · have hle : ‖ξ‖ ≤ r := by
        simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hr h
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hle.trans (le_max_left _ _)) n)
        (norm_nonneg _)
    · change -ξ ∉ K → g ξ = 0 at hξ
      simp [hξ h]
  rw [bandSpatialValue_eq_inverseSpectrum hK hu, bandSpatialValue_eq_inverseSpectrum hK hBand,
    Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_comp_neg]
  change 𝓕 (fun ξ => S (-ξ)) x =
    ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (𝓕 g)) x (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i))
  rw [metricHessianTrace_fourier A g hg.aestronglyMeasurable hMom]
  rw [Real.fourier_eq, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [hn.quasiMeasurePreserving.ae hSym] with ξ hξ
  have heven : affineMetricDiffusionSymbol A (-ξ) = affineMetricDiffusionSymbol A ξ := by
    simp [affineMetricDiffusionSymbol, inner_neg_left]
  change S (-ξ) = affineMetricDiffusionSymbol A (-ξ) • g ξ at hξ
  rw [hξ, heven]

end NavierStokes
