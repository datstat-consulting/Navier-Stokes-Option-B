import PeriodicAffineOwnedReceiverCaps
import CutoffSecondDirectionalDerivative
import PeriodicLowCutoffStoppedDrift
import AffineCutoffShellDetector

open Filter Set
open scoped ContDiff SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem norm_space_CLM_le_sum_basis {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Space →L[ℝ] Y) : ‖A‖ ≤ ∑ i : Fin 3, ‖A (basis i)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  have hBasis : (∑ i : Fin 3, x i • basis i) = x := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  have hx : A x = ∑ i : Fin 3, x i • A (basis i) := by
    conv_lhs => rw [← hBasis]
    simp only [map_sum, map_smul]
  rw [hx, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm ‖A (basis i)‖]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (norm_nonneg _)

/-- On the plateau, the actual Taylor remainder has the bound of the
    Schwartz drift coefficients used by the generator. -/
theorem norm_parabolicAffineRemainderDrift_le_of_cutoffTaylor_plateau
    (ζ : V → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (a M : ℝ) (F : Space ≃L[ℝ] Space) (center x : Space) (w : Space → Space)
    {Q : ℝ} (hQ : 0 ≤ Q) (hOne : ζ (chart.symm x) = 1)
    (hCoeff : ∀ i, |periodicLowCutoffTaylorCoefficients ζ hζ hζc a M F center w i (chart.symm x)| ≤ Q) :
    ‖parabolicAffineRemainderDrift a F (periodicLowFrequencyVelocity M w) center x‖ ≤ Q := by
  apply (pi_norm_le_iff_of_nonneg hQ).mpr
  intro i
  rw [Real.norm_eq_abs]
  have he := periodicLowCutoffTaylorCoefficients_apply ζ hζ hζc a M F center w i (chart.symm x)
  have h := hCoeff i
  rw [he] at h
  simpa only [chart.apply_symm_apply, hOne, one_mul] using h

set_option maxHeartbeats 1700000 in
/-- The plateau shell uses a derivative of the state cutoff on every
    transport term. A remainder growing at most linearly still gives
    fixed velocity-shell coefficients for a physical-width cutoff. -/
theorem exists_fixedWidth_plateau_shellVelocity_coefficients
    {χ₀ : Space → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₀c : HasCompactSupport χ₀)
    {W ν E Q : ℝ} (hW : 0 < W) (hν : 0 ≤ ν) (hE : 0 ≤ E) (hQ : 0 ≤ Q) :
    ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ {a : ℝ}, 1 ≤ a →
      ∀ (F : Space ≃L[ℝ] Space), ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ low : Space → Space,
      let χ := scaledCutoff (a / W) χ₀
      (∀ x ∈ tsupport χ, ‖low x‖ ≤ Q * a) →
      (∀ x, |fderiv ℝ χ x (low x) - ν * metricCutoffLaplacian F χ x| ≤ A) ∧
      (∀ (i : Fin 3) x, |fderiv ℝ χ x (F.symm (basis i))| ≤ B) := by
  have hgrad : ContDiff ℝ ∞ (fderiv ℝ χ₀) := hχ₀.fderiv_right (by simp)
  have hhess : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ₀)) := hgrad.fderiv_right (by simp)
  have hgradc : HasCompactSupport (fderiv ℝ χ₀) := hχ₀c.fderiv ℝ
  have hhessc : HasCompactSupport (fderiv ℝ (fderiv ℝ χ₀)) := hgradc.fderiv ℝ
  obtain ⟨G, hG⟩ := hgradc.exists_bound_of_continuousOn hgrad.continuous.continuousOn
  let size (x : Space) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ‖(fderiv ℝ (fderiv ℝ χ₀) x (basis i)) (basis j)‖
  have hSize : Continuous size := continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ =>
      ((hhess.continuous.clm_apply (continuous_const (y := basis i))).clm_apply
        (continuous_const (y := basis j))).norm
  obtain ⟨H, hH⟩ := hhessc.exists_bound_of_continuousOn hSize.continuousOn
  let G₀ := max 0 G
  let H₀ := max 0 H
  have hG₀ : 0 ≤ G₀ := le_max_left _ _
  have hH₀ : 0 ≤ H₀ := le_max_left _ _
  have hGrad (x : Space) : ‖fderiv ℝ χ₀ x‖ ≤ G₀ := by
    by_cases hx : x ∈ tsupport (fderiv ℝ χ₀)
    · exact (hG x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact hG₀
  have hHess (x : Space) : ‖fderiv ℝ (fderiv ℝ χ₀) x‖ ≤ H₀ := by
    by_cases hx : x ∈ tsupport (fderiv ℝ (fderiv ℝ χ₀))
    · calc
        _ ≤ ∑ i : Fin 3, ‖fderiv ℝ (fderiv ℝ χ₀) x (basis i)‖ := norm_space_CLM_le_sum_basis _
        _ ≤ size x := Finset.sum_le_sum fun i _ => norm_space_CLM_le_sum_basis _
        _ = ‖size x‖ := (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
        _ ≤ _ := (hH x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx]
      refine (norm_space_CLM_le_sum_basis (0 : Space →L[ℝ] (Space →L[ℝ] ℝ))).trans ?_
      simpa only [ContinuousLinearMap.zero_apply, norm_zero, Finset.sum_const_zero] using hH₀
  let A := G₀ * W * Q + ν * (W ^ 2 * (3 * H₀ * E ^ 2))
  let B := G₀ * W * E
  refine ⟨A, by dsimp only [A]; positivity, B, by dsimp only [B]; positivity, ?_⟩
  intro a ha F hF low χ hlow
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hRadius : 0 < a / W := div_pos ha₀ hW
  have hWbound : (a / W)⁻¹ ≤ W := by
    rw [inv_div, div_le_iff₀ ha₀]
    exact le_mul_of_one_le_right hW.le ha
  have hDir (i : Fin 3) : ‖F.symm (basis i)‖ ≤ E := by
    have hb : ‖basis i‖ ≤ (1 : ℝ) := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      by_cases h : j = i <;> simp [basis, Pi.single_apply, h]
    exact ((F.symm.toContinuousLinearMap.le_of_opNorm_le hF) (basis i)).trans
      (mul_le_of_le_one_right hE hb)
  have hLap (x : Space) : ‖metricCutoffLaplacian F χ₀ x‖ ≤ 3 * H₀ * E ^ 2 := by
    have hD (i : Fin 3) : ‖fderiv ℝ (fun y => fderiv ℝ χ₀ y (F.symm (basis i))) x
        (F.symm (basis i))‖ ≤ H₀ * E ^ 2 := by
      let d := F.symm (basis i)
      rw [cutoff_second_directional_eq_fderiv_fderiv χ₀ hχ₀]
      calc
        _ ≤ ‖fderiv ℝ (fderiv ℝ χ₀) x d‖ * ‖d‖ := (fderiv ℝ (fderiv ℝ χ₀) x d).le_opNorm d
        _ ≤ (H₀ * E) * E := mul_le_mul
          (((fderiv ℝ (fderiv ℝ χ₀) x).le_opNorm d).trans
            (mul_le_mul (hHess x) (hDir i) (norm_nonneg _) hH₀))
          (hDir i) (norm_nonneg _) (by positivity)
        _ = H₀ * E ^ 2 := by ring
    unfold metricCutoffLaplacian
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hD i).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hScaledGrad (x : Space) : ‖fderiv ℝ χ x‖ ≤ (a / W)⁻¹ * G₀ :=
    norm_fderiv_scaledCutoff_le (hχ₀.differentiable (by simp)) hG₀ hGrad hRadius x
  constructor
  · intro x
    by_cases hx : x ∈ tsupport χ
    · rw [← Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · calc
          _ ≤ ((a / W)⁻¹ * G₀) * (Q * a) :=
            ((fderiv ℝ χ x).le_opNorm _).trans
              (mul_le_mul (hScaledGrad x) (hlow x hx) (norm_nonneg _) (by positivity))
          _ = G₀ * W * Q := by rw [inv_div]; field_simp [ha₀.ne']
      · change ‖ν * metricCutoffLaplacian F (scaledCutoff (a / W) χ₀) x‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg hν,
          metricCutoffLaplacian_scaledCutoff hχ₀, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hWbound 2)
            (hLap _) (norm_nonneg _) (sq_nonneg _)) hν
    · rw [fderiv_of_notMem_tsupport ℝ hx, ContinuousLinearMap.zero_apply,
        cutoffShell_metricLaplacian_off_support F hx, mul_zero, sub_zero, abs_zero]
      dsimp only [A]
      positivity
  · intro i x
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ χ x‖ * ‖F.symm (basis i)‖ := (fderiv ℝ χ x).le_opNorm _
      _ ≤ (W * G₀) * E := mul_le_mul
        ((hScaledGrad x).trans (mul_le_mul_of_nonneg_right hWbound hG₀)) (hDir i)
        (norm_nonneg _) (by positivity)
      _ = B := by dsimp only [B]; ring

#print axioms norm_parabolicAffineRemainderDrift_le_of_cutoffTaylor_plateau
#print axioms exists_fixedWidth_plateau_shellVelocity_coefficients

end NavierStokes
