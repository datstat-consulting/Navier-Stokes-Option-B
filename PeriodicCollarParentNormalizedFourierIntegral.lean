import PeriodicCollarParentNormalizedFourierDerivatives

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem terminalAtomNormalizedFrequency_inverse_apply {scale : ℝ} (F : Space ≃L[ℝ] Space)
    (z : GridPhase) (ξ : V) :
    spatialTranspose F.toContinuousLinearMap (terminalAtomNormalizedFrequency scale F z ξ) =
      (scale / periodicDyadicScale z.1) • chart ξ := by
  have h := spatialTranspose_symm_apply F.symm (chart ξ)
  rw [ContinuousLinearEquiv.symm_symm] at h
  simp only [terminalAtomNormalizedFrequency, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, h]

noncomputable def terminalNormalizedFrequencyBox (hi E : ℝ) : Set V :=
  chart ⁻¹' Metric.closedBall 0 ((hi * (‖spatialTranspose‖ * E)) * (6 / (2 * Real.pi)))

theorem isCompact_terminalNormalizedFrequencyBox (hi E : ℝ) : IsCompact (terminalNormalizedFrequencyBox hi E) :=
  chart.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
theorem terminalNormalizedContinuumFourierProfile_support_subset {scale hi E : ℝ} (hscale : 0 < scale)
    (hhi : 0 < hi) (F : Space ≃L[ℝ] Space) (hF : ‖F.toContinuousLinearMap‖ ≤ E)
    (H : Finset GridPhase) (hH : ∀ z ∈ H, periodicDyadicScale z.1 ≤ hi * scale)
    (center : Space) (a : OwnershipInputPacketIndex → ℂ) (i : Fin 3) :
    tsupport (periodicCollarParentNormalizedContinuumFourierProfile scale F center H a i) ⊆
      terminalNormalizedFrequencyBox hi E := by
  apply closure_minimal _ (isCompact_terminalNormalizedFrequencyBox hi E).isClosed
  intro ξ hξ
  by_contra hOut
  apply hξ
  unfold periodicCollarParentNormalizedContinuumFourierProfile
  rw [Finset.sum_eq_zero, mul_zero]
  intro z hz
  apply Finset.sum_eq_zero
  intro j _
  have hR := periodicDyadicScale_pos z.1
  have hE : 0 ≤ E := (norm_nonneg _).trans hF
  let y := terminalAtomNormalizedFrequency scale F z ξ
  let q : Space := fun l => (z.2.2 l : ℝ) / periodicDyadicScale z.1
  have hAway : y ∉ tsupport (terminalGradientGaussianProfile i j q) := by
    intro hy
    apply hOut
    change chart ξ ∈ Metric.closedBall 0 ((hi * (‖spatialTranspose‖ * E)) * (6 / (2 * Real.pi)))
    rw [Metric.mem_closedBall, dist_zero_right]
    have hyNorm := norm_le_of_mem_tsupport_terminalGradientGaussianProfile i j q hy
    have hTrans : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ ‖spatialTranspose‖ * E :=
      (spatialTranspose.le_opNorm _).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
    have hInv := (spatialTranspose F.toContinuousLinearMap).le_opNorm y
    rw [show spatialTranspose F.toContinuousLinearMap y =
      (scale / periodicDyadicScale z.1) • chart ξ from terminalAtomNormalizedFrequency_inverse_apply F z ξ,
      norm_smul, Real.norm_of_nonneg (div_nonneg hscale.le hR.le)] at hInv
    have hInv' : ‖chart ξ‖ ≤ (periodicDyadicScale z.1 / scale) * (‖spatialTranspose F.toContinuousLinearMap‖ * ‖y‖) := by
      refine ((le_div_iff₀ (div_pos hscale hR)).mpr (by simpa only [mul_comm (‖chart ξ‖)] using hInv)).trans_eq ?_
      field_simp [hscale.ne', hR.ne']
      <;> ring
    have hRatio := (div_le_iff₀ hscale).mpr (hH z hz)
    exact hInv'.trans ((mul_le_mul hRatio (mul_le_mul hTrans hyNorm (norm_nonneg y)
      (mul_nonneg (norm_nonneg spatialTranspose) hE)) (by positivity) hhi.le).trans_eq (by ring))
  have hz₀ := image_eq_zero_of_notMem_tsupport hAway
  dsimp only [q, y] at hz₀
  simp only [terminalCenteredAtomFourierProfile, terminalCenteredGradientGaussianProfile, hz₀, Complex.ofReal_zero,
    zero_mul, smul_zero, mul_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem integrable_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile
    (m : ℕ) {scale hi E : ℝ} (hscale : 0 < scale) (hhi : 0 < hi)
    (F : Space ≃L[ℝ] Space) (hF : ‖F.toContinuousLinearMap‖ ≤ E)
    (H : Finset GridPhase) (hH : ∀ z ∈ H, periodicDyadicScale z.1 ≤ hi * scale)
    (center : Space) (a : OwnershipInputPacketIndex → ℂ) (i : Fin 3) :
    Integrable (fun ξ : V => ‖iteratedFDeriv ℝ m
      (periodicCollarParentNormalizedContinuumFourierProfile scale F center H a i) ξ‖) := by
  let K := terminalNormalizedFrequencyBox hi E
  have hK : IsCompact K := isCompact_terminalNormalizedFrequencyBox _ _
  let Fp := periodicCollarParentNormalizedContinuumFourierProfile scale F center H a i
  let f (ξ : V) := ‖iteratedFDeriv ℝ m Fp ξ‖
  have hS := terminalNormalizedContinuumFourierProfile_support_subset hscale hhi F hF H hH center a i
  have hOut (ξ : V) (hξ : ξ ∉ K) : f ξ = 0 := by
    have hh : ξ ∉ tsupport (iteratedFDeriv ℝ m Fp) :=
      fun h => hξ (hS (tsupport_iteratedFDeriv_subset m h))
    simp only [f, image_eq_zero_of_notMem_tsupport hh, norm_zero]
  have hFpc : ContDiff ℝ ∞ Fp := by
    apply contDiff_const.mul
    exact ContDiff.sum fun z _ => ContDiff.sum fun j _ => contDiff_const.mul
      ((contDiff_terminalCenteredAtomFourierProfile z _ center i j).comp (terminalAtomNormalizedFrequency scale F z).contDiff)
  have hf : Continuous f := (hFpc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hEq : K.indicator f = f := by
    funext ξ
    by_cases hξ : ξ ∈ K
    · exact indicator_of_mem hξ _
    · rw [indicator_of_notMem hξ, hOut ξ hξ]
  change Integrable f
  rw [← hEq, integrable_indicator_iff hK.measurableSet]
  exact hf.continuousOn.integrableOn_compact hK

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Integrating the normalized profile's Fourier derivatives over the
    fixed chart band gives a uniform cap with the same coefficient power. -/
theorem exists_integral_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile_le
    (m : ℕ) {lo hi L E : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E) :
    ∃ C ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (F : Space ≃L[ℝ] Space),
      ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * scale) →
      ∀ (center : Space), (∀ z ∈ H, scale * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ L) →
      ∀ (a : OwnershipInputPacketIndex → ℂ) (i : Fin 3),
      (∫ ξ : V, ‖iteratedFDeriv ℝ m (periodicCollarParentNormalizedContinuumFourierProfile scale F center H a i) ξ‖) ≤
        C * scale * Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2) := by
  obtain ⟨B, hB, hDer⟩ := exists_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile_le m hlo hhi hL hE
  let K := terminalNormalizedFrequencyBox hi E
  have hK : IsCompact K := isCompact_terminalNormalizedFrequencyBox _ _
  refine ⟨(volume : Measure V).real K * B, by positivity, ?_⟩
  intro scale hscale F hF hFs H hH center hCenter a i
  let Fp := periodicCollarParentNormalizedContinuumFourierProfile scale F center H a i
  let f (ξ : V) := ‖iteratedFDeriv ℝ m Fp ξ‖
  let b := B * scale * Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2)
  have hS := terminalNormalizedContinuumFourierProfile_support_subset hscale hhi F hF H
    (fun z hz => (hH z hz).2.2) center a i
  have hOut (ξ : V) (hξ : ξ ∉ K) : f ξ = 0 := by
    have hh : ξ ∉ tsupport (iteratedFDeriv ℝ m Fp) :=
      fun h => hξ (hS (tsupport_iteratedFDeriv_subset m h))
    simp only [f, image_eq_zero_of_notMem_tsupport hh, norm_zero]
  have hFpc : ContDiff ℝ ∞ Fp := by
    apply contDiff_const.mul
    exact ContDiff.sum fun z _ => ContDiff.sum fun j _ => contDiff_const.mul
      ((contDiff_terminalCenteredAtomFourierProfile z _ center i j).comp (terminalAtomNormalizedFrequency scale F z).contDiff)
  have hf : Continuous f := (hFpc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  change (∫ ξ : V, f ξ) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hOut]
  calc
    _ ≤ ∫ ξ in K, b := integral_mono_ae (hf.continuousOn.integrableOn_compact hK)
      (continuous_const.continuousOn.integrableOn_compact hK) (Eventually.of_forall (hDer hscale F hFs H hH center hCenter a i))
    _ = _ := by rw [setIntegral_const]; simp only [smul_eq_mul, b]; ring

#print axioms exists_integral_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile_le
#print axioms integrable_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile

end NavierStokes
