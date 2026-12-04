import AffineTransportWork

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private noncomputable def transportPairing : Space →L[ℝ] Space →L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)

private theorem transportPairing_apply (v w : Space) : transportPairing v w = dotVelocity v w := by
  simp [transportPairing, dotVelocity, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

private theorem transport_sum_smul_basis (L : Space →L[ℝ] Space) (v : Space) :
    (∑ i : Fin 3, v i • L (basis i)) = L v := by
  have h : (∑ i : Fin 3, v i • basis i) = v := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  simp only [← map_smul, ← map_sum, h]

set_option maxHeartbeats 1000000 in
/-- Divergence-free transport has zero signed energy work on noncompact
    fields when the integration-by-parts terms are integrable. -/
theorem integral_dotVelocity_self_transport_eq_zero_of_integrable {W v : Space → Space}
    (hW : ContDiff ℝ 1 W) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ x, spatialDivergence v x = 0)
    (hleft : ∀ i : Fin 3, Integrable (fun x =>
      dotVelocity (v x i • W x) (fderiv ℝ W x (basis i))))
    (hright : ∀ i : Fin 3, Integrable (fun x =>
      dotVelocity (fderiv ℝ (fun y => v y i • W y) x (basis i)) (W x)))
    (hproduct : ∀ i : Fin 3, Integrable (fun x => dotVelocity (v x i • W x) (W x))) :
    (∫ x, dotVelocity (W x) (fderiv ℝ W x (v x))) = 0 := by
  let q (i : Fin 3) (x : Space) := v x i • W x
  have hq (i : Fin 3) : ContDiff ℝ 1 (q i) := (contDiff_apply ℝ ℝ i |>.comp hv).smul hW
  have hi (i : Fin 3) : Integrable (fun x => transportPairing (q i x) (fderiv ℝ W x (basis i))) := by
    simpa only [transportPairing_apply, q] using hleft i
  have hj (i : Fin 3) : Integrable (fun x => transportPairing (fderiv ℝ (q i) x (basis i)) (W x)) := by
    simpa only [transportPairing_apply, q] using hright i
  have hprod (i : Fin 3) : Integrable (fun x => transportPairing (q i x) (W x)) := by
    simpa only [transportPairing_apply, q] using hproduct i
  have hpair (i : Fin 3) :
      (∫ x, transportPairing (q i x) (fderiv ℝ W x (basis i))) =
        -∫ x, transportPairing (fderiv ℝ (q i) x (basis i)) (W x) :=
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume) (B := transportPairing)
      (hj i) (hi i) (hprod i) (fun x _ => (hq i).differentiable one_ne_zero x)
      (fun x _ => hW.differentiable one_ne_zero x)
  have hqsum (x : Space) : (∑ i : Fin 3, fderiv ℝ (q i) x (basis i)) = fderiv ℝ W x (v x) := by
    have hterm (i : Fin 3) : fderiv ℝ (q i) x (basis i) =
        v x i • fderiv ℝ W x (basis i) + coordinateDerivative i (fun y => v y i) x • W x := by
      have hdv := ((contDiff_apply ℝ ℝ i |>.comp hv).differentiable (by simp)) x
      rw [show fderiv ℝ (q i) x = _ from fderiv_fun_smul hdv (hW.differentiable one_ne_zero x)]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, transport_sum_smul_basis, ← Finset.sum_smul]
    change fderiv ℝ W x (v x) + spatialDivergence v x • W x = _
    rw [hdiv, zero_smul, add_zero]
  have hleftSum (x : Space) : (∑ i : Fin 3, transportPairing (q i x) (fderiv ℝ W x (basis i))) =
      dotVelocity (W x) (fderiv ℝ W x (v x)) := by
    rw [← transportPairing_apply, ← transport_sum_smul_basis (fderiv ℝ W x) (v x), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [q, map_smul, ContinuousLinearMap.smul_apply]
  have hrightSum (x : Space) : (∑ i : Fin 3, transportPairing (fderiv ℝ (q i) x (basis i)) (W x)) =
      dotVelocity (W x) (fderiv ℝ W x (v x)) := by
    calc
      _ = dotVelocity (fderiv ℝ W x (v x)) (W x) := by
        rw [← transportPairing_apply, ← hqsum, map_sum, ContinuousLinearMap.sum_apply]
      _ = _ := by simp only [dotVelocity, mul_comm]
  have hL : (∫ x, dotVelocity (W x) (fderiv ℝ W x (v x))) =
      ∫ x, ∑ i : Fin 3, transportPairing (q i x) (fderiv ℝ W x (basis i)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => (hleftSum x).symm)
  have hR : (∫ x, dotVelocity (W x) (fderiv ℝ W x (v x))) =
      ∫ x, ∑ i : Fin 3, transportPairing (fderiv ℝ (q i) x (basis i)) (W x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => (hrightSum x).symm)
  rw [integral_finset_sum _ (fun i _ => hi i)] at hL
  rw [integral_finset_sum _ (fun i _ => hj i)] at hR
  have hsum : (∑ i : Fin 3, ∫ x, transportPairing (q i x) (fderiv ℝ W x (basis i))) =
      -(∑ i : Fin 3, ∫ x, transportPairing (fderiv ℝ (q i) x (basis i)) (W x)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hpair i
  linarith only [hL, hR, hsum]

end NavierStokes
