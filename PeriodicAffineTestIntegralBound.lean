import PeriodicAffineReceiverUniformBound

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 2500000 in
/-- A uniform pointwise C¹ bound and an affine core give an integral
    bound over one fixed ball, independent of the test and chart center. -/
theorem integral_affineTest_le_of_core
    {E R D : ℝ} (hE : 0 ≤ E)
    (e : Space ≃L[ℝ] Space) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R)
    (hC1 : ∀ y, ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖ ≤ D) :
    (∫ y, (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)) ≤
      D * (volume : Measure Space).real (Metric.closedBall 0 (E * R)) := by
  let C : Set Space := Metric.closedBall 0 (E * R)
  let f (y : Space) := ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖
  have hC : IsCompact C := isCompact_closedBall _ _
  have hsupport : tsupport Ψ ⊆ C := by
    intro y hy
    have h := (e.symm.toContinuousLinearMap.le_opNorm (e y)).trans
      (mul_le_mul hei (hcore y hy) (norm_nonneg _) hE)
    have heval : e.symm.toContinuousLinearMap (e y) = y := e.symm_apply_apply y
    rw [heval] at h
    simpa only [C, Metric.mem_closedBall, dist_zero_right] using h
  have hf : Continuous f := hΨ.continuous.norm.add (hΨ.continuous_fderiv one_ne_zero).norm
  have hzero (y : Space) (hy : y ∉ C) : f y = 0 := by
    have hy' : y ∉ tsupport Ψ := fun h => hy (hsupport h)
    simp only [f, image_eq_zero_of_notMem_tsupport hy', fderiv_of_notMem_tsupport ℝ hy', norm_zero, add_zero]
  calc
    _ = ∫ y in C, f y := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ _y in C, D := setIntegral_mono_on (hf.continuousOn.integrableOn_compact hC)
      (continuous_const.continuousOn.integrableOn_compact hC) hC.measurableSet (fun y _ => hC1 y)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

end NavierStokes
