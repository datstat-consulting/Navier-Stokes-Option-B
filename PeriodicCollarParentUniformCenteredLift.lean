import PeriodicCollarParentNormalizedFourierIdentity
import PeriodicCollarParentNormalizedFourierIntegral
import PeriodicCollarParentInverseFourierDecay

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem iteratedLineDerivOp_constant_eq_iterate {E F : Type*} [LineDeriv E F F]
    (b : E) (m : ℕ) (f : F) :
    LineDeriv.iteratedLineDerivOp (fun _ : Fin m => b) f = ((LineDeriv.lineDerivOp b)^[m] f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change LineDeriv.lineDerivOp b (LineDeriv.iteratedLineDerivOp (fun _ : Fin m => b) f) = _
    rw [ih]

private theorem norm_iterate_lineDeriv_chart_basis_le (ψ : 𝓢(V, ℂ)) (i : Fin 3) (m : ℕ) (ξ : V) :
    ‖(((LineDeriv.lineDerivOp (chart.symm (basis i)) : 𝓢(V, ℂ) → 𝓢(V, ℂ)))^[m] ψ) ξ‖ ≤
      ‖iteratedFDeriv ℝ m (ψ : V → ℂ) ξ‖ := by
  rw [← iteratedLineDerivOp_constant_eq_iterate, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  have hNorm : ‖chart.symm (basis i)‖ = 1 := by
    have hSq : ‖chart.symm (basis i)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [basis, Pi.single_apply]
    nlinarith only [hSq, norm_nonneg (chart.symm (basis i))]
  simpa only [hNorm, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ m (ψ : V → ℂ) ξ).le_opNorm (fun _ : Fin m => chart.symm (basis i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7600000 in
/-- A sampled collar with a bounded normalized coefficient power has an
    exact centered affine Schwartz lift with a uniform sixth-order
    spatial tail. All centers, Fourier modes and coefficient weights
    are those of the original periodic detector. -/
theorem exists_uniform_centered_affine_lift_ownershipClusterVelocityTest_grid_with_profile
    {lo hi L E M : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ (scale : ℝˣ), 0 < (scale : ℝ) → ∀ (F : Space ≃L[ℝ] Space),
      LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
      ∀ (center : Space),
      (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ L) →
      ∀ (a : OwnershipInputPacketIndex → ℂ) (s : ℂ),
      (scale : ℝ) * Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖s * a (Sum.inr z, j)‖ ^ 2) ≤ M →
      let J := periodicConvectionGridOwnershipInputs H
      let D := ownershipInputClusterModes J
      let v (n : WaveVector) := s • ownershipClusterVelocityTest J a n
      let corner : Space := fun i => center i - 1 / 2
      ∃ ψ : Fin 3 → 𝓢(V, ℂ),
        let Q := terminalCenteredRealSchwartzLift scale F center ψ
        (∀ (i : Fin 3) (ξ : V), (𝓕 (terminalChartSchwartzComponent scale F center (ψ i)) : 𝓢(V, ℂ)) ξ =
          periodicCollarParentNormalizedContinuumFourierProfile (scale : ℝ) F center H (fun p => s * a p) i ξ) ∧
        (∀ y, ‖Q y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) ∧
        ∀ x ∈ periodicCell corner,
          realFourierPacket D (fun n => conjugateVelocity (v n)) x = ((scale : ℝ) * Real.sqrt (scale : ℝ)) • F
            (∑' n : WaveVector, Q ((scale : ℝ) • F.symm (x + periodicCellIntegerShift n - center))) := by
  classical
  obtain ⟨B₀, hB₀, hD₀⟩ := exists_integral_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile_le
    0 hlo hhi hL hE
  obtain ⟨B₆, hB₆, hD₆⟩ := exists_integral_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile_le
    6 hlo hhi hL hE
  let B := B₀ * M + B₆ * M / (2 * Real.pi) ^ (6 : ℕ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨E * ((2 : ℝ) ^ (6 : ℕ) * B), by positivity, ?_⟩
  intro scale hscale F hdet hF hFs H hH center hCenter a s hCap J D v corner
  let anchor (z : GridPhase) := centeredTorusPointLift center (periodicPacketGridPoint z.2.1)
  have hAnchor (z : GridPhase) : torusPoint (anchor z) = periodicPacketGridPoint z.2.1 :=
    torusPoint_centeredTorusPointLift center _
  obtain ⟨ψ, _, hProfile, hSample⟩ := exists_schwartz_lift_ownershipClusterVelocityTest_grid_with_profile H a s anchor hAnchor
  let θ (i : Fin 3) := terminalChartSchwartzComponent scale F center (ψ i)
  let Q := terminalCenteredRealSchwartzLift scale F center ψ
  have hFourier (i : Fin 3) : ((𝓕 (θ i) : 𝓢(V, ℂ)) : V → ℂ) =
      periodicCollarParentNormalizedContinuumFourierProfile (scale : ℝ) F center H (fun p => s * a p) i := by
    funext ξ
    exact fourier_terminalChartSchwartzComponent_eq_normalizedContinuumFourierProfile scale hscale F hdet center H
      (fun p => s * a p) i (ψ i) (fun η => hProfile η i) ξ
  have hPower (b : ℝ) (hb : 0 ≤ b) :
      b * (scale : ℝ) * Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖s * a (Sum.inr z, j)‖ ^ 2) ≤ b * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hCap hb
  have hBase (i : Fin 3) : (∫ ξ : V, ‖(𝓕 (θ i) : 𝓢(V, ℂ)) ξ‖) ≤ B := by
    have hh := hD₀ hscale F hF hFs H hH center hCenter (fun p => s * a p) i
    simp only [← hFourier, norm_iteratedFDeriv_zero] at hh
    exact (hh.trans (hPower B₀ hB₀)).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hB₆ hM) (by positivity)))
  have hHigh (i j : Fin 3) :
      (∫ ξ : V, ‖(((LineDeriv.lineDerivOp (chart.symm (basis j)) : 𝓢(V, ℂ) → 𝓢(V, ℂ)))^[(6 : ℕ)]
         (𝓕 (θ i))) ξ‖) ≤ (2 * Real.pi) ^ (6 : ℕ) * B := by
    have hh := hD₆ hscale F hF hFs H hH center hCenter (fun p => s * a p) i
    rw [← hFourier] at hh
    refine (integral_mono_ae (((LineDeriv.lineDerivOp (chart.symm (basis j)) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[6]
      (𝓕 (θ i))).integrable.norm) ?_ (Filter.Eventually.of_forall fun ξ => norm_iterate_lineDeriv_chart_basis_le _ _ _ ξ)).trans ?_
    · rw [hFourier]
      exact integrable_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile
        6 hscale hhi F hF H (fun z hz => (hH z hz).2.2) center (fun p => s * a p) i
    · refine (hh.trans (hPower B₆ hB₆)).trans ?_
      calc
        B₆ * M = (2 * Real.pi) ^ (6 : ℕ) * (B₆ * M / (2 * Real.pi) ^ (6 : ℕ)) := by
          field_simp [Real.pi_ne_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hB₀ hM)) (by positivity)
  have hPoint (i : Fin 3) (x : Space) : ‖θ i (chart.symm x)‖ ≤ (2 : ℝ) ^ (6 : ℕ) * B / (1 + ‖x‖) ^ (6 : ℕ) := by
    have h := norm_schwartz_fourierInv_physical_le_of_directional_derivatives
      (𝓕 (θ i) : 𝓢(V, ℂ)) (hBase i) (hHigh i) x
    rw [FourierTransform.fourierInv_fourier_eq] at h
    exact h
  have hRep (x : Space) (i : Fin 3) : (unitCellPeriodization (fun y => ψ i (chart.symm y)) x).re =
      realFourierPacket D (fun n => conjugateVelocity (v n)) x i := by
    rw [unitCellPeriodization_schwartz_eq_sum_of_fourier_samples (ψ i) D (fun n => v n i) (fun n => ?_),
      realFourierPacket_conjugate_eq_re_periodicComplexVelocityModeSum]
    · simp only [periodicComplexVelocityModeSum, modeCharacter_eq_mFourier]; rfl
    · change (𝓕 (ψ i) : 𝓢(V, ℂ)) (euclideanWaveVector n) = _
      rw [hSample]
      by_cases hn : n ∈ D
      · rw [if_pos hn]; rfl
      · rw [if_neg hn]
        change s * ownershipClusterVelocityTest J a n i = _
        simp only [ownershipClusterVelocityTest_eq_zero_of_notMem J a hn, Pi.zero_apply, mul_zero]
  refine ⟨ψ, fun i ξ => congrFun (hFourier i) ξ, ?_, terminalCenteredRealSchwartzLift_periodization scale hscale F center ψ
    (realFourierPacket D (fun n => conjugateVelocity (v n))) hRep⟩
  intro y
  have he : Q y = F.symm (fun i => (θ i (chart.symm y)).re) := by
    simp only [Q, terminalCenteredRealSchwartzLift_apply, θ, terminalChartSchwartzComponent_apply,
      ContinuousLinearEquiv.apply_symm_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← F.symm.map_smul]
    rfl
  rw [he]
  have hV : ‖(fun i => (θ i (chart.symm y)).re)‖ ≤ (2 : ℝ) ^ (6 : ℕ) * B / (1 + ‖y‖) ^ (6 : ℕ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hPoint i y)
  exact ((F.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul hFs hV (norm_nonneg _) hE)).trans_eq (by rw [← mul_div_assoc])

set_option maxHeartbeats 3500000 in
/-- A uniformly decaying real lift periodizes to the original sampled
    collar detector in the same centered chart. -/
theorem exists_uniform_centered_affine_lift_ownershipClusterVelocityTest_grid
    {lo hi L E M : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ (scale : ℝˣ), 0 < (scale : ℝ) → ∀ (F : Space ≃L[ℝ] Space),
      LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
      ∀ (center : Space),
      (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ L) →
      ∀ (a : OwnershipInputPacketIndex → ℂ) (s : ℂ),
      (scale : ℝ) * Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖s * a (Sum.inr z, j)‖ ^ 2) ≤ M →
      let J := periodicConvectionGridOwnershipInputs H
      let D := ownershipInputClusterModes J
      let v (n : WaveVector) := s • ownershipClusterVelocityTest J a n
      let corner : Space := fun i => center i - 1 / 2
      ∃ Q : 𝓢(Space, Space),
        (∀ y, ‖Q y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) ∧
        ∀ x ∈ periodicCell corner,
          realFourierPacket D (fun n => conjugateVelocity (v n)) x = ((scale : ℝ) * Real.sqrt (scale : ℝ)) • F
            (∑' n : WaveVector, Q ((scale : ℝ) • F.symm (x + periodicCellIntegerShift n - center))) := by
  obtain ⟨C, hC, hLift⟩ := exists_uniform_centered_affine_lift_ownershipClusterVelocityTest_grid_with_profile hlo hhi hL hE hM
  refine ⟨C, hC, ?_⟩
  intro scale hscale F hdet hF hFs H hH center hCenter a s hCap J D v corner
  obtain ⟨ψ, _, hDecay, hRep⟩ := hLift scale hscale F hdet hF hFs H hH center hCenter a s hCap
  exact ⟨terminalCenteredRealSchwartzLift scale F center ψ, hDecay, hRep⟩

#print axioms exists_uniform_centered_affine_lift_ownershipClusterVelocityTest_grid
#print axioms exists_uniform_centered_affine_lift_ownershipClusterVelocityTest_grid_with_profile

end NavierStokes
