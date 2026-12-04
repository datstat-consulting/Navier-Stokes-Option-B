import AffineTransportWork

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private noncomputable def shellPairing (v : Space) : Space →L[ℝ] ℝ :=
  ∑ i : Fin 3, v i • (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)

private theorem shellPairing_apply (v w : Space) : shellPairing v w = dotVelocity v w := by
  simp [shellPairing, dotVelocity, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

private theorem shell_dot_comm (v w : Space) : dotVelocity v w = dotVelocity w v := by
  simp only [dotVelocity, mul_comm]

private theorem shell_dot_smul (a : ℝ) (v w : Space) :
    dotVelocity (a • v) w = a * dotVelocity v w := by
  simp [dotVelocity, ← Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- Transfer constant-direction derivatives from the velocity to compact
    coefficient-weighted tests. The terms without derivatives are kept. -/
theorem integral_dotVelocity_directionalShellWork_transpose
    {ι : Type*} [Fintype ι] (a : Space → ℝ) (b : ι → Space → ℝ) (d : ι → Space)
    {w Ψ P : Space → Space} (hw : ContDiff ℝ 1 w) (ha : Continuous (fun x => a x • Ψ x))
    (hac : HasCompactSupport (fun x => a x • Ψ x))
    (hb : ∀ i, ContDiff ℝ 1 (fun x => b i x • Ψ x))
    (hbc : ∀ i, HasCompactSupport (fun x => b i x • Ψ x))
    (hP : Integrable (fun x => dotVelocity (Ψ x) (P x))) :
    (∫ x, dotVelocity (Ψ x) (a x • w x + (∑ i, b i x • fderiv ℝ w x (d i)) + P x)) =
      (∫ x, dotVelocity
        (a x • Ψ x - ∑ i, fderiv ℝ (fun y => b i y • Ψ y) x (d i)) (w x)) +
      ∫ x, dotVelocity (Ψ x) (P x) := by
  let q (i : ι) (x : Space) := b i x • Ψ x
  let left (i : ι) (x : Space) := dotVelocity (q i x) (fderiv ℝ w x (d i))
  let right (i : ι) (x : Space) := dotVelocity (fderiv ℝ (q i) x (d i)) (w x)
  let v (x : Space) := dotVelocity (a x • Ψ x) (w x)
  have hv : Integrable v := integrable_dotVelocity_of_hasCompactSupport_left ha hw.continuous hac
  have hl (i : ι) : Integrable (left i) := integrable_dotVelocity_of_hasCompactSupport_left
    (hb i).continuous ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hbc i)
  have hr (i : ι) : Integrable (right i) := integrable_dotVelocity_of_hasCompactSupport_left
    (((hb i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    hw.continuous ((hbc i).fderiv_apply ℝ (d i))
  have hparts (i : ι) : (∫ x, left i x) = -(∫ x, right i x) := by
    have hdiv : ∀ x, spatialDivergence (fun _ => d i) x = 0 := by
      intro x
      simp [spatialDivergence, coordinateDerivative]
    exact integral_dotVelocity_transport_eq_neg_of_divergence_zero hw (hb i) contDiff_const (hbc i) hdiv
  have hleft (x : Space) :
      dotVelocity (Ψ x) (a x • w x + (∑ i, b i x • fderiv ℝ w x (d i)) + P x) =
        v x + (∑ i, left i x) + dotVelocity (Ψ x) (P x) := by
    simp only [v, left, q, shell_dot_smul, ← shellPairing_apply (Ψ x), map_add, map_sum, map_smul, smul_eq_mul]
  have hright (x : Space) :
      dotVelocity (a x • Ψ x - ∑ i, fderiv ℝ (fun y => b i y • Ψ y) x (d i)) (w x) =
        v x - ∑ i, right i x := by
    simp only [v, right, q, shell_dot_comm _ (w x), ← shellPairing_apply (w x), map_sub, map_sum]
  simp_rw [hleft, hright]
  have hls : Integrable (fun x => ∑ i, left i x) := integrable_finset_sum _ (fun i _ => hl i)
  have hrs : Integrable (fun x => ∑ i, right i x) := integrable_finset_sum _ (fun i _ => hr i)
  have hsumP : (∫ x, v x + (∑ i, left i x) + dotVelocity (Ψ x) (P x)) =
      (∫ x, v x + ∑ i, left i x) + ∫ x, dotVelocity (Ψ x) (P x) := integral_add (hv.add hls) hP
  have hsumL : (∫ x, v x + ∑ i, left i x) = (∫ x, v x) + ∫ x, ∑ i, left i x := integral_add hv hls
  have hsumR : (∫ x, v x - ∑ i, right i x) = (∫ x, v x) - ∫ x, ∑ i, right i x := integral_sub hv hrs
  have hleftInt : (∫ x, ∑ i, left i x) = ∑ i, ∫ x, left i x := integral_finset_sum _ fun i _ => hl i
  have hrightInt : (∫ x, ∑ i, right i x) = ∑ i, ∫ x, right i x := integral_finset_sum _ fun i _ => hr i
  rw [hsumP, hsumL, hsumR, hleftInt, hrightInt]
  simp_rw [hparts, Finset.sum_neg_distrib, sub_eq_add_neg]

end NavierStokes
