import AffineSchwartzPressureGradient
import AffineLerayCommonKernel

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "κ" => (2 * (Real.pi : ℂ) * Complex.I)

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ C³ := InnerProductSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private noncomputable def frequencyCLM : V →L[ℝ] C³ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i))

private theorem affineFrequencyCovector_ne_zero {ξ : V} (hξ : ξ ≠ 0) :
    affineFrequencyCovector ξ ≠ 0 := by
  intro h
  apply hξ
  apply PiLp.ext
  intro i
  have hi := congrArg (fun z : C³ => z i) h
  exact Complex.ofReal_eq_zero.mp hi

private theorem derivativeFactor_ne_zero : κ ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem pressureDenominator_ne_zero (D : C³ ≃L[ℂ] C³) {ξ : V} (hξ : ξ ≠ 0) :
    (↑(‖D (affineFrequencyCovector ξ)‖ ^ 2) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr
    (fun h => affineFrequencyCovector_ne_zero hξ (D.injective (h.trans (map_zero D).symm)))))

private noncomputable def pressureWeight (D : C³ ≃L[ℂ] C³) (η : 𝓢(V, ℂ))
    (i : Fin 3) (ξ : V) : ℂ :=
  η ξ * starRingEnd ℂ (D (affineFrequencyCovector ξ) i) /
    (κ * ↑(‖D (affineFrequencyCovector ξ)‖ ^ 2))

private theorem pressureWeight_temperate (D : C³ ≃L[ℂ] C³) (η : 𝓢(V, ℂ))
    (hη : HasCompactSupport (⇑η)) (hzero : (0 : V) ∉ tsupport (⇑η)) (i : Fin 3) :
    Function.HasTemperateGrowth (pressureWeight D η i) := by
  have hsupp : HasCompactSupport (pressureWeight D η i) := hη.mono (by
    intro ξ hξ
    by_contra hηξ
    have hval := Function.notMem_support.mp hηξ
    exact hξ (by simp only [pressureWeight, hval, zero_mul, zero_div]))
  apply hsupp.hasTemperateGrowth
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (⇑η)).isOpen_compl.mem_nhds hzero] with y hy
    have hy' : η y = 0 := Function.notMem_support.mp (fun h => hy (subset_tsupport _ h))
    simp only [pressureWeight, hy', zero_mul, zero_div]
  · let Dreal : C³ →L[ℝ] C³ :=
      { toFun := D
        map_add' := D.map_add
        map_smul' := fun r z => by
          change D (r • z) = r • D z
          simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using D.map_smul (r : ℂ) z
        cont := D.continuous }
    let A := Dreal.comp frequencyCLM
    have hA : ContDiff ℝ ∞ (fun y => D (affineFrequencyCovector y)) := by
      exact A.contDiff
    let proj : C³ →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).toContinuousLinearMap
    have hnum : ContDiff ℝ ∞ (fun y => η y * starRingEnd ℂ (D (affineFrequencyCovector y) i)) := by
      exact η.smooth'.mul (Complex.conjCLE.contDiff.comp (proj.contDiff.comp hA))
    have hn : ContDiff ℝ ∞ (fun y => ‖D (affineFrequencyCovector y)‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp hA
    have hnξ : ‖D (affineFrequencyCovector ξ)‖ ^ 2 ≠ 0 :=
      Complex.ofReal_ne_zero.mp (pressureDenominator_ne_zero D hξ)
    have hinv : ContDiffAt ℝ ∞ (fun y => (‖D (affineFrequencyCovector y)‖ ^ 2)⁻¹) ξ :=
      hn.contDiffAt.inv hnξ
    have hcast : ContDiffAt ℝ ∞
        (fun y => (↑((‖D (affineFrequencyCovector y)‖ ^ 2)⁻¹) : ℂ)) ξ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hinv
    have hweight : pressureWeight D η i = fun y =>
        η y * starRingEnd ℂ (D (affineFrequencyCovector y) i) *
          (κ⁻¹ * (↑((‖D (affineFrequencyCovector y)‖ ^ 2)⁻¹) : ℂ)) := by
      funext y
      simp only [pressureWeight, Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hweight]
    exact hnum.contDiffAt.mul ((contDiffAt_const (c := κ⁻¹)).mul hcast)

/-- The scalar pressure recovered from the complementary Leray component
    of an annular force. The Fourier cutoff equals one across the force band
    and vanishes in a neighborhood of the origin. -/
noncomputable def affineAnnularPressure (D : C³ ≃L[ℂ] C³) (η : 𝓢(V, ℂ)) (g : 𝓢(V, C³)) :
    𝓢(V, ℂ) :=
  𝓕⁻ (∑ i : Fin 3, SchwartzMap.smulLeftCLM ℂ (pressureWeight D η i)
    (SchwartzMap.postcompCLM
      ((EuclideanSpace.proj i : C³ →L[ℂ] ℂ).comp D.toContinuousLinearMap) (𝓕 g)))

set_option maxHeartbeats 9000000 in
/-- Adding the recovered pressure gradient to the projected force gives
    the full annular force in physical coordinates. -/
theorem affinePhysicalLeray_add_annularPressureGradient
    (D : C³ ≃L[ℂ] C³) (η : 𝓢(V, ℂ)) (g : 𝓢(V, C³))
    (hη : HasCompactSupport (⇑η)) (hzero : (0 : V) ∉ tsupport (⇑η))
    (hband : ∀ ξ, η ξ ≠ 1 → (𝓕 g : 𝓢(V, C³)) ξ = 0) :
    affinePhysicalLeray D (g.toLp 2 vol) +
      (schwartzPressureGradient (affineAnnularPressure D η g)).toLp 2 vol = g.toLp 2 vol := by
  let p := affineAnnularPressure D η g
  let gradP := schwartzPressureGradient p
  let ĝ := (𝓕 (g.toLp 2 vol) : Packet)
  have hp (ξ : V) :
      (𝓕 p : 𝓢(V, ℂ)) ξ =
        η ξ * ⟪D (affineFrequencyCovector ξ), D ((𝓕 g : 𝓢(V, C³)) ξ)⟫_ℂ /
        (κ * ↑(‖D (affineFrequencyCovector ξ)‖ ^ 2)) := by
    simp only [p, affineAnnularPressure, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.sum_apply, PiLp.inner_apply, RCLike.inner_apply]
    simp_rw [SchwartzMap.smulLeftCLM_apply_apply (pressureWeight_temperate D η hη hzero _),
      SchwartzMap.postcompCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, pressureWeight, smul_eq_mul, Finset.mul_sum,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (EuclideanSpace.proj i : C³ →L[ℂ] ℂ) (D ((𝓕 g : 𝓢(V, C³)) ξ)) =
      (D ((𝓕 g : 𝓢(V, C³)) ξ)).ofLp i from rfl]
    ring
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affinePhysicalLeray D (g.toLp 2 vol) + gradP.toLp 2 vol) : Packet) = ĝ
  rw [show (𝓕 (affinePhysicalLeray D (g.toLp 2 vol) + gradP.toLp 2 vol) : Packet) =
      (𝓕 (affinePhysicalLeray D (g.toLp 2 vol)) : Packet) + 𝓕 (gradP.toLp 2 vol) from
    map_add (Lp.fourierTransformₗᵢ V C³) _ _, fourier_affinePhysicalLeray]
  apply Lp.ext
  have hgrad := ae_fourier_schwartz_pressure_gradient p gradP (fun i x =>
    schwartzPressureGradient_apply p x i)
  have hFp : (𝓕 (p.toLp 2 vol) : Lp ℂ 2 vol) =
      (𝓕 p : 𝓢(V, ℂ)).toLp 2 vol := SchwartzMap.toLp_fourier_eq p
  rw [hFp] at hgrad
  have hg : ĝ = (𝓕 g : 𝓢(V, C³)).toLp 2 vol := SchwartzMap.toLp_fourier_eq g
  filter_upwards [Lp.coeFn_add (affineBesselLerayCoordinate D ĝ) (𝓕 (gradP.toLp 2 vol)),
    coeFn_affineBesselLerayCoordinate D ĝ, hgrad,
    (𝓕 p : 𝓢(V, ℂ)).coeFn_toLp 2 vol,
    (𝓕 g : 𝓢(V, C³)).coeFn_toLp 2 vol] with ξ hadd hL hgradξ hpξ hgξ
  rw [hadd]
  change (affineBesselLerayCoordinate D ĝ) ξ + (𝓕 (gradP.toLp 2 vol) : Packet) ξ = ĝ ξ
  rw [hL, hgradξ, hpξ, hg, hgξ, affineBesselLeraySymbol_apply, hp ξ]
  by_cases hξ : η ξ = 1
  · have hFreq : ξ ≠ 0 := by
      intro h
      subst ξ
      have hη0 : η 0 = 0 := Function.notMem_support.mp (fun h => hzero (subset_tsupport _ h))
      rw [hη0] at hξ
      exact zero_ne_one hξ
    have hden := pressureDenominator_ne_zero D hFreq
    have hfactor : κ * (η ξ * ⟪D (affineFrequencyCovector ξ), D ((𝓕 g : 𝓢(V, C³)) ξ)⟫_ℂ /
          (κ * ↑(‖D (affineFrequencyCovector ξ)‖ ^ 2))) =
        ⟪D (affineFrequencyCovector ξ), D ((𝓕 g : 𝓢(V, C³)) ξ)⟫_ℂ /
          (↑(‖D (affineFrequencyCovector ξ)‖ ^ 2) : ℂ) := by
      rw [hξ, one_mul]
      field_simp [derivativeFactor_ne_zero, hden]
    rw [hfactor, sub_add_cancel]
  · simp [hband ξ hξ]

/-- When an annular force difference vanishes after the affine projection,
    one fixed Euclidean pressure operator recovers it in every frame. -/
theorem annularPressureGradient_eq_of_affinePhysicalLeray_eq_zero
    (D : C³ ≃L[ℂ] C³) (η : 𝓢(V, ℂ)) (g : 𝓢(V, C³))
    (hη : HasCompactSupport (⇑η)) (hzero : (0 : V) ∉ tsupport (⇑η))
    (hband : ∀ ξ, η ξ ≠ 1 → (𝓕 g : 𝓢(V, C³)) ξ = 0)
    (hLeray : affinePhysicalLeray D (g.toLp 2 vol) = 0) :
    (schwartzPressureGradient
      (affineAnnularPressure (ContinuousLinearEquiv.refl ℂ C³) η g)).toLp 2 vol = g.toLp 2 vol := by
  let I := ContinuousLinearEquiv.refl ℂ C³
  have hEuclidean : affinePhysicalLeray I (g.toLp 2 vol) = 0 := by
    rw [← affinePhysicalLeray_comp_commonKernel I D, hLeray, map_zero]
  simpa only [hEuclidean, zero_add] using
    affinePhysicalLeray_add_annularPressureGradient I η g hη hzero hband

end NavierStokes
