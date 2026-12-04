import PeriodicAffineHighPairOutput
import PeriodicAffineSeparatedNonzeroSource
import PeriodicAffineHighOutputSquare
import PeriodicAffineHighLinearInput
import PeriodicAffineKernelSeparatedProfiles

open MeasureTheory
open scoped Classical

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- A high second-input affine source test is bounded by the two test
    energies with explicit cutoff decay. The second-input cutoff must be
    at least twice the low first-input cutoff. -/
theorem norm_sq_finiteAffineResidualSource_high_le_core_energy
    {M scale E R cutoff : ℝ} (hM : 1 ≤ M) (hscale : 1 ≤ scale)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < scale)
    (hcutoff : 0 < cutoff) (hseparate : 2 * M ≤ cutoff)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, cutoff ≤ frequencyMagnitude k)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) :
    let A := scale⁻¹
    let C := scale ^ 3 / cutoff ^ 2
    let α := 3 * scale⁻¹ ^ 3 * E ^ 2
    let β := 3 * scale⁻¹
    let U := ∫ y, ‖Ψ y‖ ^ 2
    let D := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
    let Dmix := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + D
    let Ltail := (5 * M) ^ 3 * (2 * (α ^ 2 * (729 * C * E ^ 2 * U) +
      β ^ 2 * (729 * C * (scale⁻¹ ^ 2 * E ^ 2 * R) ^ 2 * D)))
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
        (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
      2 * (360 * A ^ 2 * (81 * (scale / (cutoff / 2)) * E ^ 4 * Dmix) +
        2 * (18 * (2 * M) * A ^ 2 * (81 * (scale / cutoff ^ 2) * E ^ 4 * Dmix) + 18 * Ltail)) := by
  classical
  intro A C α β U D Dmix Ltail
  let J := affineResidualInputPairs M S
  let O := J.image (fun z => z.1.1 + z.2.1)
  let Z := affineKernelOutputProfile scale e center Ψ
  let L := affineKernelLinearProfile scale e center Ψ
  let W := ∑ k ∈ O, Z k ^ 2 / frequencyMagnitude k
  let V := ∑ k ∈ S, Z k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹
  let G := ∑ k ∈ S, L k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hA : 0 ≤ A := inv_nonneg.mpr ha.le
  have hSzero : (0 : WaveVector) ∉ S := by
    intro h
    have hzero := hS 0 h
    simp [frequencyMagnitude, waveLengthSq_zero] at hzero
    linarith
  have hOfreq : ∀ k ∈ O, cutoff / 2 ≤ frequencyMagnitude k :=
    affineResidualInputPairs_outputs_ge_of_second_high hseparate S hS
  have hOzero : (0 : WaveVector) ∉ O := by
    intro h
    have hzero := hOfreq 0 h
    simp [frequencyMagnitude, waveLengthSq_zero] at hzero
    linarith
  have hcover (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 + z.2.1 ∈ O :=
    Finset.mem_image_of_mem _ hz
  have hpoint (z : PeriodicSourceIndex) (_hz : z ∈ J) :
      ‖affineResidualSourceKernel scale e center Ψ z‖ ≤
        A * Z (z.1.1 + z.2.1) +
        (A * Z z.2.1 + frequencyMagnitude z.1.1 * L z.2.1) := by
    rcases z with ⟨⟨n, j⟩, ⟨k, i⟩⟩
    have hcoeff : ‖(scale⁻¹ : ℂ)‖ = A := by
      simp only [A, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.le]
    simpa only [hcoeff, add_assoc] using
      norm_affineResidualSourceKernel_le_separated_profiles scale e center hΨ hΨc n k j i
  have hsource := norm_sq_finiteAffineSource_le_three_profiles_nonzero hM hA S O hSzero hOzero
    (affineResidualSourceKernel scale e center Ψ) Z (fun k => A * Z k) L
    (affineKernelOutputProfile_nonneg scale e center Ψ)
    (fun k _ => mul_nonneg hA (affineKernelOutputProfile_nonneg scale e center Ψ k))
    (fun k _ => affineKernelLinearProfile_nonneg scale e center Ψ k) hcover hpoint
  have hconstEq : (∑ k ∈ S, (A * Z k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) = A ^ 2 * V := by
    dsimp only [V]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hconstEq] at hsource
  have hW : W ≤ 81 * (scale / (cutoff / 2)) * E ^ 4 * Dmix :=
    affineKernelOutputProfile_high_le_core_energy hscale hE hlarge (by positivity)
      e hdet he hei center hΨ hΨc hcore O hOfreq
  have hV : V ≤ 81 * (scale / cutoff ^ 2) * E ^ 4 * Dmix :=
    affineKernelOutputProfile_high_sq_le_core_energy hscale hE hlarge hcutoff
      e hdet he hei center hΨ hΨc hcore S hS
  have hG : (5 * M) ^ 3 * G ≤ Ltail :=
    affineKernelLinearInput_high_le_core_energy (le_of_lt (zero_lt_one.trans_le hM))
      hscale hE hR hlarge hcutoff e hdet he hei center hΨ hΨc hcore S hS
  have hout := mul_le_mul_of_nonneg_left hW (show 0 ≤ 360 * A ^ 2 by positivity)
  have hconst := mul_le_mul_of_nonneg_left hV (show 0 ≤ 18 * (2 * M) * A ^ 2 by positivity)
  have hlinear := mul_le_mul_of_nonneg_left hG (show 0 ≤ (18 : ℝ) by norm_num)
  change ‖finitePeriodicSourceTest 1 J (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
    2 * (360 * A ^ 2 * W + 2 * (18 * (2 * M) * (A ^ 2 * V) + 18 * (5 * M) ^ 3 * G)) at hsource
  nlinarith only [hsource, hout, hconst, hlinear]

end NavierStokes
