import PeriodicCollarParentChartL2
import RootPacketRealProjectionBand
import RootMatchedMaskMomentum

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private noncomputable def componentInjection (i : Fin 3) : ℂ →L[ℂ] C³ :=
  ContinuousLinearMap.toSpanSingleton ℂ (complexAffineVelocity (basis i))

/-- Assemble a Euclidean Schwartz velocity from the three scalar chart
    components of its exact Fourier lift. -/
noncomputable def terminalComplexChartSchwartzVelocity (f : Fin 3 → 𝓢(V, ℂ)) : 𝓢(V, C³) :=
  ∑ i : Fin 3, SchwartzMap.postcompCLM (componentInjection i) (f i)

theorem terminalComplexChartSchwartzVelocity_apply
    (f : Fin 3 → 𝓢(V, ℂ)) (y : V) (j : Fin 3) : terminalComplexChartSchwartzVelocity f y j = f j y := by
  simp only [terminalComplexChartSchwartzVelocity, SchwartzMap.sum_apply, SchwartzMap.postcompCLM_apply,
    componentInjection, ContinuousLinearMap.toSpanSingleton_apply]
  change (∑ i : Fin 3, f i y * (basis i j : ℂ)) = _
  rw [Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ h
    simp [basis, h]
  · simp

private theorem fourier_schwartz_postcomp_apply (M : C³ →L[ℂ] C³) (w : 𝓢(V, C³)) (ξ : V) :
    (𝓕 (SchwartzMap.postcompCLM M w) : 𝓢(V, C³)) ξ = M ((𝓕 w : 𝓢(V, C³)) ξ) := by
  let phase (y : V) := ((𝐞 (-⟪y, ξ⟫_ℝ) : Circle) : ℂ)
  have hPhase : Continuous phase := continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  have hInt := (w.integrable (μ := (volume : Measure V))).bdd_smul 1 hPhase.aestronglyMeasurable
    (Eventually.of_forall fun y => (Circle.norm_coe (𝐞 (-⟪y, ξ⟫_ℝ))).le)
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  change (∫ y, phase y • M (w y)) = M (∫ y, phase y • w y)
  have hComm : (∫ y, M (phase y • w y)) = M (∫ y, phase y • w y) := M.integral_comp_comm hInt
  rw [← hComm]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change phase y • M (w y) = M (phase y • w y)
    rw [map_smul]

theorem fourier_terminalComplexChartSchwartzVelocity_apply
    (f : Fin 3 → 𝓢(V, ℂ)) (ξ : V) (j : Fin 3) :
    (𝓕 (terminalComplexChartSchwartzVelocity f) : 𝓢(V, C³)) ξ j = (𝓕 (f j) : 𝓢(V, ℂ)) ξ := by
  let w := terminalComplexChartSchwartzVelocity f
  let M : C³ →L[ℂ] ℂ := EuclideanSpace.proj j
  let phase (y : V) := ((𝐞 (-⟪y, ξ⟫_ℝ) : Circle) : ℂ)
  have hPhase : Continuous phase := continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  have hInt := (w.integrable (μ := (volume : Measure V))).bdd_smul 1 hPhase.aestronglyMeasurable
    (Eventually.of_forall fun y => (Circle.norm_coe (𝐞 (-⟪y, ξ⟫_ℝ))).le)
  change M ((𝓕 w : 𝓢(V, C³)) ξ) = _
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  change M (∫ y, phase y • w y) = ∫ y, phase y • f j y
  have hComm : (∫ y, M (phase y • w y)) = M (∫ y, phase y • w y) := M.integral_comp_comm hInt
  rw [← hComm]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change M (phase y • w y) = phase y • f j y
    rw [map_smul, show M (w y) = f j y from terminalComplexChartSchwartzVelocity_apply f y j]

theorem sum_mul_complexAffineOperator_eq_spatialTranspose (F : Space →L[ℝ] Space) (x : Space) (z : C³) :
    (∑ i : Fin 3, (x i : ℂ) * complexAffineOperator F z i) =
      ∑ i : Fin 3, (spatialTranspose F x i : ℂ) * z i := by
  let u : Space := fun i => (z i).re
  let v : Space := fun i => (z i).im
  have hz : z = complexAffineVelocity u + Complex.I • complexAffineVelocity v := by
    apply PiLp.ext
    intro i
    change z i = ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hsum (c : Space) :
      (∑ i : Fin 3, (x i : ℂ) * (F c i : ℂ)) = ∑ i : Fin 3, (spatialTranspose F x i : ℂ) * (c i : ℂ) := by
    exact_mod_cast (dotVelocity_spatialTranspose F x c).symm
  rw [hz, map_add, map_smul, complexAffineOperator_apply_real, complexAffineOperator_apply_real]
  change (∑ i : Fin 3, (x i : ℂ) * ((F u i : ℂ) + Complex.I * (F v i : ℂ))) =
    ∑ i : Fin 3, (spatialTranspose F x i : ℂ) * ((u i : ℂ) + Complex.I * (v i : ℂ))
  have hSplit (a b c : Fin 3 → ℂ) :
      (∑ i, a i * (b i + Complex.I * c i)) = (∑ i, a i * b i) + Complex.I * ∑ i, a i * c i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hSplit, hSplit, hsum u, hsum v]

theorem fourier_terminalComplexChartSchwartzVelocity_postcomp
    (F : Space →L[ℝ] Space) (f : Fin 3 → 𝓢(V, ℂ)) (ξ : V) :
    (𝓕 (SchwartzMap.postcompCLM (complexAffineOperator F) (terminalComplexChartSchwartzVelocity f)) : 𝓢(V, C³)) ξ =
      complexAffineOperator F (WithLp.toLp 2 (fun i : Fin 3 => (𝓕 (f i) : 𝓢(V, ℂ)) ξ)) := by
  rw [fourier_schwartz_postcomp_apply]
  congr 1
  exact PiLp.ext fun i => fourier_terminalComplexChartSchwartzVelocity_apply f ξ i

set_option maxHeartbeats 3400000 in
/-- The exact physical real readout preserves transverse Fourier
    coefficients on a compact band. -/
theorem ae_fourier_rootPacketRealProjection_transverse {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K)
    (hTrans : ∀ᵐ ξ ∂(volume : Measure V),
      (∑ i : Fin 3, (ξ i : ℂ) * (𝓕 u : Packet) ξ i) = 0) :
    ∀ᵐ ξ ∂(volume : Measure V),
      (∑ i : Fin 3, (ξ i : ℂ) * (𝓕 (rootPacketRealProjection u) : Packet) ξ i) = 0 := by
  have hNeg := (volume : Measure V).measurePreserving_neg.quasiMeasurePreserving.ae hTrans
  filter_upwards [ae_rootPacketRealProjection_fourier_of_packetFourierBand hK hu, hTrans, hNeg] with ξ hReal hT hN
  have hN' : (∑ i : Fin 3, (ξ i : ℂ) * (𝓕 u : Packet) (-ξ) i) = 0 := by
    have hEq (i : Fin 3) : ((-ξ) i : ℂ) = -(ξ i : ℂ) := Complex.ofReal_neg _
    simp only [hEq, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at hN
    exact hN
  have hStar : (∑ i : Fin 3, (ξ i : ℂ) * star ((𝓕 u : Packet) (-ξ) i)) = 0 := by
    have h := congrArg (starRingEnd ℂ) hN'
    simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero, Complex.star_def] using h
  simp_rw [hReal, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib, hT, hStar, add_zero, zero_div]

set_option maxHeartbeats 3200000 in
theorem affinePhysicalLeray_refl_eq_self_of_ae_fourier_transverse (u : Packet)
    (hTrans : ∀ᵐ ξ ∂(volume : Measure V),
      (∑ i : Fin 3, (ξ i : ℂ) * (𝓕 u : Packet) ξ i) = 0) :
    affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) u = u := by
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) u) : Packet) = 𝓕 u
  rw [fourier_affinePhysicalLeray]
  apply Lp.ext
  filter_upwards [coeFn_affineBesselLerayCoordinate (ContinuousLinearEquiv.refl ℂ C³) (𝓕 u), hTrans] with ξ hξ hT
  rw [hξ, affineBesselLeraySymbol_apply]
  simp only [ContinuousLinearEquiv.refl_apply]
  have hInner : ⟪affineFrequencyCovector ξ, (𝓕 u : Packet) ξ⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hT
    change ⟪(ξ i : ℂ), (𝓕 u : Packet) ξ i⟫_ℂ = _
    rw [RCLike.inner_apply', Complex.conj_ofReal, mul_comm]
  rw [hInner, zero_div, zero_smul, sub_zero]

#print axioms fourier_terminalComplexChartSchwartzVelocity_postcomp
#print axioms sum_mul_complexAffineOperator_eq_spatialTranspose
#print axioms ae_fourier_rootPacketRealProjection_transverse
#print axioms affinePhysicalLeray_refl_eq_self_of_ae_fourier_transverse

end NavierStokes
