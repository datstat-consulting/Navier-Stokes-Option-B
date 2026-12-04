import AffineCutoffShellDetector
import PeriodicLowFrequencyCutoffResidual

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The shell transport coefficients use the same stopped Taylor drift as
    the compact-band generator. -/
theorem affineCutoffShellVelocity_transport_eq_cutoffTaylorCoefficients
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (scale M ν : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (w : Space → Space) :
    let χS := χ ∘ chart.symm
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M e center w
    let low := parabolicAffineRemainderDrift scale e (periodicLowFrequencyVelocity M w) center
    let ρ (x : Space) : Space := fun i => q i (chart.symm x)
    (∀ x, affineCutoffShellVelocityCoefficient e ν χS low x =
      fderiv ℝ χS x (ρ x) - ν * metricCutoffLaplacian e χS x) ∧
    (∀ i : Fin 3, ∀ x, affineCutoffShellDirectionalCoefficient e ν χS low (Sum.inr i) x =
      -((1 - χS x) * ρ x i)) := by
  intro χS q low ρ
  have hρ (x : Space) : ρ x = χS x • low x := by
    funext i
    have h := periodicLowCutoffTaylorCoefficients_apply χ hχ hc scale M e center w i (chart.symm x)
    simpa only [ρ, q, χS, low, Function.comp_apply, chart.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using h
  constructor
  · intro x
    simp only [affineCutoffShellVelocityCoefficient, hρ, map_smul, smul_eq_mul]
  · intro i x
    simp only [affineCutoffShellDirectionalCoefficient, hρ, Pi.smul_apply, smul_eq_mul]
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- A pointwise envelope for the transferred detector in terms of the actual
    cutoff coefficients and the represented test's first derivative. -/
theorem norm_affineCutoffShellVelocityDetector_le_coefficients
    (e : Space ≃L[ℝ] Space) (ν : ℝ) {χ : Space → ℝ} {low Ψ : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hlow : ContDiff ℝ 1 low) (hΨ : ContDiff ℝ 1 Ψ) (x : Space) :
    let a := affineCutoffShellVelocityCoefficient e ν χ low
    let b := affineCutoffShellDirectionalCoefficient e ν χ low
    let d := affineCutoffShellDirection e
    ‖affineCutoffShellVelocityDetector e ν χ low Ψ x‖ ≤
      ‖a x‖ * ‖Ψ x‖ + (∑ i : Fin 3 ⊕ Fin 3,
        (‖b i x‖ * (‖fderiv ℝ Ψ x‖ * ‖d i‖) + ‖fderiv ℝ (b i) x (d i)‖ * ‖Ψ x‖)) := by
  intro a b d
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgradSmooth : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hgrad : ContDiff ℝ 1 (fderiv ℝ χ) := hgradSmooth.of_le (by simp)
  have hb (i : Fin 3 ⊕ Fin 3) : ContDiff ℝ 1 (b i) := by
    rcases i with i | i
    · exact (contDiff_const (c := -2 * ν)).mul
        (hgrad.clm_apply (contDiff_const (c := e.symm (basis i))))
    · exact ((hχ₁.mul (contDiff_const.sub hχ₁)).mul ((contDiff_apply ℝ ℝ i).comp hlow)).neg
  let S := Fin 3 ⊕ Fin 3
  let v (i : S) := fderiv ℝ (fun y => b i y • Ψ y) x (d i)
  have hterm (i : S) : ‖v i‖ ≤
      ‖b i x‖ * (‖fderiv ℝ Ψ x‖ * ‖d i‖) + ‖fderiv ℝ (b i) x (d i)‖ * ‖Ψ x‖ := by
    change ‖fderiv ℝ (b i • Ψ) x (d i)‖ ≤ _
    rw [fderiv_smul ((hb i).differentiable one_ne_zero x) (hΨ.differentiable one_ne_zero x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply]
    calc
      _ ≤ ‖b i x‖ * ‖fderiv ℝ Ψ x (d i)‖ + ‖fderiv ℝ (b i) x (d i)‖ * ‖Ψ x‖ := by
        simpa only [norm_smul] using norm_add_le (b i x • fderiv ℝ Ψ x (d i)) (fderiv ℝ (b i) x (d i) • Ψ x)
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) le_rfl
  change ‖a x • Ψ x - ∑ i, v i‖ ≤ _
  calc
    _ ≤ ‖a x • Ψ x‖ + ‖∑ i, v i‖ := norm_sub_le _ _
    _ ≤ ‖a x‖ * ‖Ψ x‖ + ∑ i, ‖v i‖ := by
      rw [norm_smul]
      exact add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hterm i))

end NavierStokes
