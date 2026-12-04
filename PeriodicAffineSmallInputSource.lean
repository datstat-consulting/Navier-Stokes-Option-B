import FourierLatticeSmallInput
import PeriodicAffineLargeInputSource
import PeriodicAffineWeightedFourierSampling

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

/-- The small-input part of the derivative kernel on the nonzero output
    modes. Its zero output is already zero by integration by parts. -/
noncomputable def smallInputSourceKernel (M : ℝ) (H : PeriodicSourceIndex → ℂ) : PeriodicSourceIndex → ℂ :=
  {z : PeriodicSourceIndex |
    min (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) ≤ M ∧ z.1.1 + z.2.1 ≠ 0}.indicator H

theorem smallInputSourceKernel_eq_cutoff_of_output_zero (M : ℝ) (H : PeriodicSourceIndex → ℂ)
    (hH : ∀ z : PeriodicSourceIndex, z.1.1 + z.2.1 = 0 → H z = 0) :
    smallInputSourceKernel M H =
      {z : PeriodicSourceIndex | min (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) ≤ M}.indicator H := by
  classical
  funext z
  simp only [smallInputSourceKernel, Set.indicator_apply, Set.mem_setOf_eq]
  by_cases hz : z.1.1 + z.2.1 = 0
  · simp [hz, hH z hz]
  · simp [hz]

set_option maxHeartbeats 5500000 in
/-- Compact chart sampling gives the small-input gain for the actual
    transposed high-convection derivative profile. -/
theorem exists_affineHighDerivativeKernel_smallInput_bound
    {scale M : ℝ} (hscale : 1 ≤ scale) (hM : 1 ≤ M)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (S : Set WaveVector) (j i : Fin 3) :
    let F := affineHighDerivativeProfile scale e Ψ j i
    let H := smallInputSourceKernel M (affineHighDerivativeKernel scale e center Ψ S j i)
    ∃ hk : Summable (periodicSourceKernelWeight H),
      ‖periodicSourceTest zero_lt_one H hk‖ ^ 2 ≤
        (720 * M * scale) * (2 * (∫ y, ‖F y‖) ^ 2 + ∫ y, ‖F y‖ ^ 2) := by
  classical
  intro F H
  let W (m n : WaveVector) := min (frequencyMagnitude m) (frequencyMagnitude n) ≤ M ∧ m + n ≠ 0
  let Z (k : WaveVector) := ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖
  let C (k : WaveVector) := 80 * M / frequencyMagnitude k ^ 2
  have hF : Continuous F := continuous_affineHighDerivativeProfile scale e hΨ j i
  have hFcore := (tsupport_affineHighDerivativeProfile_subset scale e Ψ j i).trans hcore
  have hH (z : PeriodicSourceIndex) :
      ‖affineHighDerivativeKernel scale e center Ψ S j i z‖ ≤ Z (z.1.1 + z.2.1) := by
    by_cases hz : z.1.1 ∈ S ∧ z.1.2 = j ∧ z.2.2 = i
    · simp [affineHighDerivativeKernel, Z, F, hz]
    · simp [affineHighDerivativeKernel, Z, hz]
  have hC (k : WaveVector) (D : Finset WaveVector) (hD : ∀ m ∈ D, W m (k - m)) :
      (∑ m ∈ D, (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹) ≤ C k := by
    by_cases hk : k = 0
    · have hD0 : D = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro m hm
        exact (hD m hm).2 (by rw [add_comm, sub_add_cancel, hk])
      simp [hD0, hk, C, frequencyMagnitude, waveLengthSq]
    · exact sum_inv_frequency_sq_convolution_le_of_small_input D hk hM (fun m hm => (hD m hm).1)
  have hfinite (J : Finset PeriodicSourceIndex) :
      (∑ z ∈ J, periodicSourceKernelWeight H z) ≤ (720 * M * scale) * (2 * (∫ y, ‖F y‖) ^ 2 + ∫ y, ‖F y‖ ^ 2) := by
    let O := J.image (fun z => z.1.1 + z.2.1)
    calc
      _ ≤ ∑ k ∈ O, 9 * (Z k ^ 2 * C k) :=
        sum_periodicSourceKernelWeight_le_restricted_input W J _ Z hH C hC
      _ = (720 * M) * ∑ k ∈ O, Z k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [C]
        rw [div_eq_mul_inv]
        ring
      _ ≤ (720 * M) * (2 * scale * (∫ y, ‖F y‖) ^ 2 + scale * ∫ y, ‖F y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_inv_frequency_sq_affineScalarFourierTest_le hscale e hdet center corner hF hFcore O) (by positivity)
      _ = _ := by ring
  have hk : Summable (periodicSourceKernelWeight H) :=
    summable_of_sum_le (fun z => by unfold periodicSourceKernelWeight; positivity) hfinite
  refine ⟨hk, ?_⟩
  simpa only [norm_sq_periodicSourceTest, one_pow, one_mul] using hk.tsum_le_of_sum_le hfinite

/-- In the convection kernel the nonzero-output convention of the small
    input estimate is the exact coordinate cutoff of the original kernel. -/
theorem smallInput_affineHighDerivativeKernel_eq_cutoff
    (M scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (S : Set WaveVector) (j i : Fin 3) :
    smallInputSourceKernel M (affineHighDerivativeKernel scale e center Ψ S j i) =
      {z : PeriodicSourceIndex | min (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) ≤ M}.indicator
        (affineHighDerivativeKernel scale e center Ψ S j i) := by
  apply smallInputSourceKernel_eq_cutoff_of_output_zero
  intro z hz
  by_cases hin : z.1.1 ∈ S ∧ z.1.2 = j ∧ z.2.2 = i
  · simp [affineHighDerivativeKernel, hin, hz, affineHighDerivativeProfile_zero_output scale e center hΨ hc j i]
  · simp [affineHighDerivativeKernel, hin]

#print axioms exists_affineHighDerivativeKernel_smallInput_bound
#print axioms smallInput_affineHighDerivativeKernel_eq_cutoff

end NavierStokes
