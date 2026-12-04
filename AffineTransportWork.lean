import AffineOneForm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Signed work of divergence-free affine transport

On a chart in the covering space a compactly supported test absorbs the
transport derivative by integration by parts. The drift can be noncompact.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private noncomputable def spatialPairing : Space →L[ℝ] Space →L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).smulRight (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)

private theorem spatialPairing_apply (v w : Space) : spatialPairing v w = dotVelocity v w := by
  simp [spatialPairing, dotVelocity, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

private theorem sum_smul_spatialBasis (L : Space →L[ℝ] Space) (v : Space) :
    (∑ i : Fin 3, v i • L (basis i)) = L v := by
  have h : (∑ i : Fin 3, v i • basis i) = v := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  simp only [← map_smul, ← map_sum, h]

private theorem integrable_spatialPairing {f g : Space → Space} (hf : Continuous f) (hg : Continuous g)
    (hcf : HasCompactSupport f) : Integrable (fun x => spatialPairing (f x) (g x)) :=
  ((spatialPairing.continuous.comp hf).clm_apply hg).integrable_of_hasCompactSupport
    (hcf.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx hz => hx (by simp [hz])))

theorem integrable_dotVelocity_of_hasCompactSupport_left {f g : Space → Space}
    (hf : Continuous f) (hg : Continuous g) (hcf : HasCompactSupport f) :
    Integrable (fun x => dotVelocity (f x) (g x)) := by
  simpa only [spatialPairing_apply] using integrable_spatialPairing hf hg hcf

theorem abs_dotVelocity_le (u v : Space) : |dotVelocity u v| ≤ 3 * (‖u‖ * ‖v‖) := by
  unfold dotVelocity
  calc
    _ ≤ ∑ i : Fin 3, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, ‖u‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 350000 in
/-- The transport derivative can be transferred to the test without a
    boundary term. Only the test needs compact support. -/
theorem integral_dotVelocity_transport_eq_neg_of_divergence_zero {W Ψ v : Space → Space}
    (hW : ContDiff ℝ 1 W) (hΨ : ContDiff ℝ 1 Ψ) (hv : ContDiff ℝ 1 v) (hΨc : HasCompactSupport Ψ)
    (hdiv : ∀ x, spatialDivergence v x = 0) :
    (∫ x, dotVelocity (Ψ x) (fderiv ℝ W x (v x))) =
      -∫ x, dotVelocity (fderiv ℝ Ψ x (v x)) (W x) := by
  let q (i : Fin 3) (x : Space) := v x i • Ψ x
  have hq (i : Fin 3) : ContDiff ℝ 1 (q i) := (contDiff_apply ℝ ℝ i |>.comp hv).smul hΨ
  have hqc (i : Fin 3) : HasCompactSupport (q i) := hΨc.of_isClosed_subset (isClosed_tsupport _)
    (closure_mono fun x hx hz => hx (by simp [q, hz]))
  have hdq (i : Fin 3) : Continuous (fun x => fderiv ℝ (q i) x (basis i)) :=
    ((hq i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdW (i : Fin 3) : Continuous (fun x => fderiv ℝ W x (basis i)) :=
    (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi (i : Fin 3) : Integrable (fun x => spatialPairing (q i x) (fderiv ℝ W x (basis i))) :=
    integrable_spatialPairing (hq i).continuous (hdW i) (hqc i)
  have hj (i : Fin 3) : Integrable (fun x => spatialPairing (fderiv ℝ (q i) x (basis i)) (W x)) :=
    integrable_spatialPairing (hdq i) hW.continuous ((hqc i).fderiv_apply ℝ (basis i))
  have hpair (i : Fin 3) :
      (∫ x, spatialPairing (q i x) (fderiv ℝ W x (basis i))) =
        -∫ x, spatialPairing (fderiv ℝ (q i) x (basis i)) (W x) :=
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume) (B := spatialPairing) (hj i) (hi i)
      (integrable_spatialPairing (hq i).continuous hW.continuous (hqc i))
      (fun x _ => (hq i).differentiable one_ne_zero x) (fun x _ => hW.differentiable one_ne_zero x)
  have hqsum (x : Space) : (∑ i : Fin 3, fderiv ℝ (q i) x (basis i)) = fderiv ℝ Ψ x (v x) := by
    have hterm (i : Fin 3) : fderiv ℝ (q i) x (basis i) =
        v x i • fderiv ℝ Ψ x (basis i) + coordinateDerivative i (fun y => v y i) x • Ψ x := by
      have hdv := ((contDiff_apply ℝ ℝ i |>.comp hv).differentiable (by simp)) x
      rw [show fderiv ℝ (q i) x = _ from fderiv_fun_smul hdv (hΨ.differentiable one_ne_zero x)]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, sum_smul_spatialBasis, ← Finset.sum_smul]
    change fderiv ℝ Ψ x (v x) + spatialDivergence v x • Ψ x = _
    rw [hdiv, zero_smul, add_zero]
  have hleft (x : Space) :
      (∑ i : Fin 3, spatialPairing (q i x) (fderiv ℝ W x (basis i))) =
        dotVelocity (Ψ x) (fderiv ℝ W x (v x)) := by
    rw [← spatialPairing_apply, ← sum_smul_spatialBasis (fderiv ℝ W x) (v x), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [q, map_smul, ContinuousLinearMap.smul_apply]
  have hright (x : Space) :
      (∑ i : Fin 3, spatialPairing (fderiv ℝ (q i) x (basis i)) (W x)) =
        dotVelocity (fderiv ℝ Ψ x (v x)) (W x) := by
    rw [← spatialPairing_apply, ← hqsum, map_sum, ContinuousLinearMap.sum_apply]
  have hL : (∫ x, dotVelocity (Ψ x) (fderiv ℝ W x (v x))) =
      ∫ x, ∑ i : Fin 3, spatialPairing (q i x) (fderiv ℝ W x (basis i)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => (hleft x).symm)
  have hR : (∫ x, dotVelocity (fderiv ℝ Ψ x (v x)) (W x)) =
      ∫ x, ∑ i : Fin 3, spatialPairing (fderiv ℝ (q i) x (basis i)) (W x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => (hright x).symm)
  rw [hL, hR]
  rw [integral_finset_sum _ (fun i _ => hi i), integral_finset_sum _ (fun i _ => hj i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hpair i

end NavierStokes
