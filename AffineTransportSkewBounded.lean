import AffineTransportSkewL2

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 2000000 in
/-- A bounded divergence-free drift with bounded first derivatives has
    zero transport energy work on an L² field with L² first derivatives. -/
theorem integral_dotVelocity_self_transport_eq_zero_of_bounded_drift {W v : Space → Space}
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hW : ContDiff ℝ 1 W) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ x, spatialDivergence v x = 0)
    (hbound : ∀ x (i : Fin 3), |v x i| ≤ B)
    (hDbound : ∀ x (i : Fin 3), |coordinateDerivative i (fun y => v y i) x| ≤ C)
    (hW₂ : MemLp W 2 volume)
    (hDW₂ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ W x (basis i)) 2 volume) :
    (∫ x, dotVelocity (W x) (fderiv ℝ W x (v x))) = 0 := by
  have hq₂ (i : Fin 3) : MemLp (fun x => v x i • W x) 2 volume := by
    have hc : Continuous (fun x => v x i • W x) := ((contDiff_apply ℝ ℝ i |>.comp hv).smul hW).continuous
    refine (hW₂.const_smul B).mono hc.aestronglyMeasurable ?_
    filter_upwards [] with x
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hbound x i) (norm_nonneg _)
  have hDq₂ (i : Fin 3) : MemLp (fun x => fderiv ℝ (fun y => v y i • W y) x (basis i)) 2 volume := by
    let g (x : Space) := fderiv ℝ W x (basis i)
    let c (x : Space) := coordinateDerivative i (fun y => v y i) x
    have hg : Continuous g := (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hc : Continuous c := by
      simpa only [c, coordinateDerivative] using
        (((contDiff_apply ℝ ℝ i |>.comp hv).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hg₁ : MemLp (fun x => v x i • g x) 2 volume := by
      have hcont : Continuous (fun x => v x i • g x) := (continuous_apply i |>.comp hv.continuous).smul hg
      refine ((hDW₂ i).const_smul B).mono hcont.aestronglyMeasurable ?_
      filter_upwards [] with x
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right (hbound x i) (norm_nonneg _)
    have hg₂ : MemLp (fun x => c x • W x) 2 volume := by
      refine (hW₂.const_smul C).mono (hc.smul hW.continuous).aestronglyMeasurable ?_
      filter_upwards [] with x
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hDbound x i) (norm_nonneg _)
    have heq : (fun x => fderiv ℝ (fun y => v y i • W y) x (basis i)) =
        (fun x => v x i • g x + c x • W x) := by
      funext x
      have hdv := ((contDiff_apply ℝ ℝ i |>.comp hv).differentiable (by simp)) x
      rw [show fderiv ℝ (fun y => v y i • W y) x = _ from
        fderiv_fun_smul hdv (hW.differentiable one_ne_zero x)]
      rfl
    rw [heq]
    exact hg₁.add hg₂
  exact integral_dotVelocity_self_transport_eq_zero_of_memLp_two hW hv hdiv hW₂ hDW₂ hq₂ hDq₂

end NavierStokes
