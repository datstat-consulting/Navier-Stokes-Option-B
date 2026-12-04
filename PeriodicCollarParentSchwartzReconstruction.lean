import PeriodicCollarParentSchwartzLift
import PeriodicRecordedAffineTerminalPeriodization

open MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem norm_physical_le_norm_chartSymm (x : Space) : ‖x‖ ≤ ‖chart.symm x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h : ‖(chart.symm x) i‖ ≤ ‖chart.symm x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖(chart.symm x) j‖) (Finset.mem_univ i)
  exact h

/-- The coordinate realization of a Schwartz component admits the
    sixth-order bound used for absolute periodization. -/
theorem exists_schwartz_physical_decay (ψ : 𝓢(V, ℂ)) :
    ∃ C ≥ (0 : ℝ), ∀ x : Space, ‖ψ (chart.symm x)‖ ≤ C / (1 + ‖x‖) ^ (6 : ℕ) := by
  let B := SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 6 0 ψ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨(2 : ℝ) ^ (6 : ℕ) * B, by positivity, fun x => ?_⟩
  have h₀ := SchwartzMap.norm_le_seminorm ℂ ψ (chart.symm x)
  have h₆ := SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ 6 (chart.symm x)
  apply le_two_pow_mul_div_one_add_pow_of_le 6 (norm_nonneg _) (norm_nonneg _)
  · exact h₀.trans (le_add_of_nonneg_right (apply_nonneg _ _))
  · refine ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_physical_le_norm_chartSymm x) _)
      (norm_nonneg _)).trans h₆).trans ?_
    exact le_add_of_nonneg_left (apply_nonneg _ _)

/-- An inverse Fourier lift read through the physical coordinate chart
    has the exact Euclidean samples required by the periodization theorem. -/
theorem unitCellPeriodization_schwartz_eq_sum_of_fourier_samples
    (ψ : 𝓢(V, ℂ)) (D : Finset WaveVector) (c : WaveVector → ℂ)
    (hSample : ∀ k, (𝓕 ψ : 𝓢(V, ℂ)) (euclideanWaveVector k) = if k ∈ D then c k else 0)
    (x : Space) : unitCellPeriodization (fun y => ψ (chart.symm y)) x = ∑ k ∈ D, c k * modeCharacter k x := by
  have hchart : MeasurePreserving (chart : V → Space) volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  let f (x : Space) := ψ (chart.symm x)
  have hfi : Integrable f := (hchart.integrable_comp_emb chart.toHomeomorph.measurableEmbedding).mp
    (by simpa only [Function.comp_apply, f, ContinuousLinearEquiv.symm_apply_apply] using ψ.integrable)
  obtain ⟨C, hC, hDecay⟩ := exists_schwartz_physical_decay ψ
  refine unitCellPeriodization_eq_sum_of_character_samples (ψ.continuous.comp chart.symm.continuous)
    hfi hC hDecay D c (fun k => ?_) x
  have hF : (∫ x : Space, modeCharacter (-k) x * f x) = (𝓕 ψ : 𝓢(V, ℂ)) (euclideanWaveVector k) := by
    rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding (fun x => modeCharacter (-k) x * f x),
      SchwartzMap.fourier_coe, Real.fourier_eq]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simp only [f, ContinuousLinearEquiv.symm_apply_apply,
        modeCharacter_neg_euclideanWaveVector, Circle.smul_def, smul_eq_mul]
  exact hF.trans (hSample k)

set_option maxHeartbeats 4400000 in
/-- The Euclidean lift of the sampled collar reconstructs the original
    real terminal detector pointwise, with its prescribed scalar cap. -/
theorem exists_periodized_schwartz_lift_ownershipClusterVelocityTest_grid_with_anchors (H : Finset GridPhase)
    (a : OwnershipInputPacketIndex → ℂ) (s : ℂ) (anchor : GridPhase → Space)
    (hAnchor : ∀ z, torusPoint (anchor z) = periodicPacketGridPoint z.2.1) :
    let J := periodicConvectionGridOwnershipInputs H
    let D := ownershipInputClusterModes J
    let v (n : WaveVector) := s • ownershipClusterVelocityTest J a n
    ∃ ψ : Fin 3 → 𝓢(V, ℂ), (∀ i, HasCompactSupport (𝓕 (ψ i) : 𝓢(V, ℂ))) ∧
      ∀ (x : Space) (i : Fin 3),
        (unitCellPeriodization (fun y => ψ i (chart.symm y)) x).re =
          realFourierPacket D (fun n => conjugateVelocity (v n)) x i := by
  classical
  intro J D v
  obtain ⟨ψ, hSupport, hSample⟩ := exists_schwartz_lift_ownershipClusterVelocityTest_grid_with_anchors H a s anchor hAnchor
  change ∀ n i, (𝓕 (ψ i) : 𝓢(V, ℂ)) (euclideanWaveVector n) = s * ownershipClusterVelocityTest J a n i at hSample
  refine ⟨ψ, hSupport, fun x i => ?_⟩
  rw [unitCellPeriodization_schwartz_eq_sum_of_fourier_samples (ψ i) D (fun n => v n i) (fun n => ?_),
    realFourierPacket_conjugate_eq_re_periodicComplexVelocityModeSum]
  · simp only [periodicComplexVelocityModeSum, modeCharacter_eq_mFourier]
    rfl
  · rw [hSample]
    by_cases hn : n ∈ D
    · simp only [if_pos hn, v, Pi.smul_apply, smul_eq_mul]
    · simp only [if_neg hn, ownershipClusterVelocityTest_eq_zero_of_notMem J a hn, Pi.zero_apply, mul_zero]

/-- The sampled detector also has a Schwartz periodization when no
    physical representatives have already been specified. -/
theorem exists_periodized_schwartz_lift_ownershipClusterVelocityTest_grid (H : Finset GridPhase)
    (a : OwnershipInputPacketIndex → ℂ) (s : ℂ) :
    let J := periodicConvectionGridOwnershipInputs H
    let D := ownershipInputClusterModes J
    let v (n : WaveVector) := s • ownershipClusterVelocityTest J a n
    ∃ ψ : Fin 3 → 𝓢(V, ℂ), (∀ i, HasCompactSupport (𝓕 (ψ i) : 𝓢(V, ℂ))) ∧
      ∀ (x : Space) (i : Fin 3),
        (unitCellPeriodization (fun y => ψ i (chart.symm y)) x).re =
          realFourierPacket D (fun n => conjugateVelocity (v n)) x i := by
  classical
  choose anchor hAnchor using fun z : GridPhase =>
    isOpenQuotientMap_torusPoint.surjective (periodicPacketGridPoint z.2.1)
  exact exists_periodized_schwartz_lift_ownershipClusterVelocityTest_grid_with_anchors H a s anchor hAnchor

#print axioms unitCellPeriodization_schwartz_eq_sum_of_fourier_samples
#print axioms exists_periodized_schwartz_lift_ownershipClusterVelocityTest_grid
#print axioms exists_periodized_schwartz_lift_ownershipClusterVelocityTest_grid_with_anchors

end NavierStokes
