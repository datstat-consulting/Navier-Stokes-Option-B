import AffineBandLerayDivergenceDefect
import RootAffinePressureMetric

open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "ScalarPacket" => Lp ℂ 2 (volume : Measure V)
local notation "Field" => 𝓢(V, C³)
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private noncomputable abbrev e := EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev κ : ℂ := 2 * Real.pi * Complex.I

/-- The scalar divergence of the index-raised Schwartz one-form. -/
noncomputable def affineSchwartzMetricDivergence (D : C³ ≃L[ℂ] C³) (f : Field) : 𝓢(V, ℂ) :=
  let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
  ∑ i : Fin 3, ∂ₛ (e i) (SchwartzMap.postcompCLM ((EuclideanSpace.proj i).comp M) f)

private theorem fourier_affineSchwartz_postcomp_apply
    (A : C³ →L[ℂ] ℂ) (f : Field) (ξ : V) :
    (𝓕 (SchwartzMap.postcompCLM A f) : 𝓢(V, ℂ)) ξ = A ((𝓕 f : Field) ξ) := by
  let g (x : V) := 𝐞 (-⟪x, ξ⟫_ℝ) • f x
  have hg : Integrable g vol := by
    refine (f.integrable (μ := vol)).norm.mono' ?_ ?_
    · have hinner : Continuous (fun x : V => ⟪x, ξ⟫_ℝ) := continuous_id.inner continuous_const
      exact ((Real.continuous_fourierChar.comp hinner.neg).smul f.continuous).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        simp only [g, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, le_rfl]
  simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.fourier_coe, Real.fourier_eq]
  calc
    _ = ∫ x : V, A (g x) := by
      refine integral_congr_ae ?_
      filter_upwards [] with x
      simp only [g, Circle.smul_def, map_smul]
    _ = _ := A.integral_comp_comm hg

private theorem fourier_schwartz_scalar_lineDeriv_apply
    (i : Fin 3) (f : 𝓢(V, ℂ)) (ξ : V) :
    (𝓕 (∂ₛ (e i) f) : 𝓢(V, ℂ)) ξ = κ * (ξ i : ℂ) * (𝓕 f : 𝓢(V, ℂ)) ξ := by
  have hW : Function.HasTemperateGrowth (fun x : V => ⟪x, e i⟫_ℝ) := by
    rw [show (fun x : V => ⟪x, e i⟫_ℝ) = (innerSL ℝ (e i) : V → ℝ) from
      funext fun x => (real_inner_comm x (e i)).symm]
    exact (innerSL ℝ (e i)).hasTemperateGrowth
  have hInner : ⟪ξ, e i⟫_ℝ = ξ i := by
    rw [real_inner_comm]
    exact EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin 3) ξ i
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  change κ • SchwartzMap.smulLeftCLM ℂ (fun x : V => ⟪x, e i⟫_ℝ) (𝓕 f) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hW, hInner]
  change κ * ((ξ i : ℝ) • (𝓕 f : 𝓢(V, ℂ)) ξ) = _
  exact (congrArg (κ * ·) Complex.real_smul).trans (mul_assoc _ _ _).symm

set_option maxHeartbeats 1250000 in
/-- The metric divergence uses the exact angular pairing in the affine
    Leray symbol. The Fourier sign agrees with the physical derivative. -/
theorem fourier_affineSchwartzMetricDivergence_apply
    (D : C³ ≃L[ℂ] C³) (f : Field) (ξ : V) :
    (𝓕 (affineSchwartzMetricDivergence D f) : 𝓢(V, ℂ)) ξ =
      κ * ⟪D (affineFrequencyCovector ξ), D ((𝓕 f : Field) ξ)⟫_ℂ := by
  let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
  let z := (𝓕 f : Field) ξ
  unfold affineSchwartzMetricDivergence
  rw [FourierTransform.fourier_sum]
  simp only [SchwartzMap.sum_apply, fourier_schwartz_scalar_lineDeriv_apply,
    fourier_affineSchwartz_postcomp_apply, ContinuousLinearMap.comp_apply]
  calc
    _ = ∑ i : Fin 3, κ * ((ξ i : ℂ) * (M z) i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact mul_assoc _ _ _
    _ = κ * (∑ i : Fin 3, (ξ i : ℂ) * (M z) i) := (Finset.mul_sum ..).symm
    _ = κ * ⟪affineFrequencyCovector ξ, M z⟫_ℂ := by
      congr 1
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      change (ξ i : ℂ) * (M z) i = ⟪(ξ i : ℂ), (M z) i⟫_ℂ
      rw [RCLike.inner_apply', Complex.conj_ofReal, mul_comm]
    _ = _ := congrArg (κ * ·)
      (ContinuousLinearMap.adjoint_inner_right D.toContinuousLinearMap (affineFrequencyCovector ξ) (D z))

/-- The same scalar symbol holds for the physical L² packets represented
    by the Schwartz one-form and its metric divergence. -/
theorem ae_fourier_affineSchwartzMetricDivergence_toLp
    (D : C³ ≃L[ℂ] C³) (f : Field) :
    ∀ᵐ ξ ∂vol,
      (𝓕 ((affineSchwartzMetricDivergence D f).toLp 2 vol) : ScalarPacket) ξ =
        κ * ⟪D (affineFrequencyCovector ξ), D ((𝓕 (f.toLp 2 vol) : Packet) ξ)⟫_ℂ := by
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (affineSchwartzMetricDivergence D f) : 𝓢(V, ℂ)).coeFn_toLp 2 vol,
    (𝓕 f : Field).coeFn_toLp 2 vol] with ξ hdiv hf
  rw [hdiv, hf, fourier_affineSchwartzMetricDivergence_apply]

set_option maxHeartbeats 1550000 in
/-- For a real chart one-form this Schwartz readout is its ordinary
    divergence after raising the covector with the same affine frame. -/
theorem affineSchwartzMetricDivergence_apply_of_real
    (F : Space ≃L[ℝ] Space) (f : Field) {W : Space → Space} (hW : Differentiable ℝ W)
    (hf : ∀ y : V, f y = complexAffineVelocity (W (chart y))) (y : V) :
    affineSchwartzMetricDivergence (affineFrameInverseTranspose F) f y =
      (spatialDivergence (fun x => affineSharp F (W x)) (chart y) : ℂ) := by
  let D := affineFrameInverseTranspose F
  let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
  let g (i : Fin 3) (x : Space) := affineSharp F (W x) i
  have hBasis (i : Fin 3) : chart (e i) = basis i := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hComponent (i : Fin 3) :
      (SchwartzMap.postcompCLM ((EuclideanSpace.proj i).comp M) f : V → ℂ) =
        fun x => (g i (chart x) : ℂ) := by
    funext x
    rw [SchwartzMap.postcompCLM_apply, ContinuousLinearMap.comp_apply, hf]
    have hM := affineFramePressureMetric_apply_real F (W (chart x))
    change M (complexAffineVelocity (W (chart x))) = _ at hM
    rw [hM]
    rfl
  have hDerivative (i : Fin 3) :
      (∂ₛ (e i) (SchwartzMap.postcompCLM ((EuclideanSpace.proj i).comp M) f)) y =
        (coordinateDerivative i (g i) (chart y) : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hComponent]
    let A := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).comp (affineSharp F)
    have hDiff : Differentiable ℝ (g i) := A.differentiable.comp hW
    have hd := Complex.ofRealCLM.hasFDerivAt.comp y
      (((hDiff (chart y)).hasFDerivAt).comp y chart.hasFDerivAt)
    change (fderiv ℝ (Complex.ofRealCLM ∘ g i ∘ chart) y) (e i) = _
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (↑(fderiv ℝ (g i) (chart y) (chart (e i))) : ℂ) = _
    rw [hBasis]
    rfl
  change (∑ i : Fin 3, ∂ₛ (e i) (SchwartzMap.postcompCLM ((EuclideanSpace.proj i).comp M) f)) y =
    (spatialDivergence (fun x => affineSharp F (W x)) (chart y) : ℂ)
  rw [SchwartzMap.sum_apply, spatialDivergence, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => hDerivative i

#print axioms ae_fourier_affineSchwartzMetricDivergence_toLp
#print axioms affineSchwartzMetricDivergence_apply_of_real

end NavierStokes
