import PeriodicAffineFiniteFamilySourceParent

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- A smooth spatial family keeps a jointly continuous spatial derivative
    when its finite-dimensional parameters vary continuously in time. -/
theorem continuousOn_movingSpatialDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (F : E × Space → Space) (hF : ContDiff ℝ ∞ F)
    (c : ℝ → E) (hc : ContinuousOn c I) :
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => F (c z.1, x)) z.2)
      (I ×ˢ (univ : Set Space)) := by
  have hline (t : ℝ) (x : Space) :
      HasFDerivAt (fun y : Space => (c t, y)) (ContinuousLinearMap.inr ℝ E Space) x := by
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (ContinuousLinearMap.inr ℝ E Space).hasFDerivAt.add_const (c t, (0 : Space))
  have heq (z : ℝ × Space) :
      fderiv ℝ (fun x => F (c z.1, x)) z.2 =
        (fderiv ℝ F (c z.1, z.2)).comp (ContinuousLinearMap.inr ℝ E Space) :=
    (((hF.differentiable (by simp)) (c z.1, z.2)).hasFDerivAt.comp z.2 (hline z.1 z.2)).fderiv
  simp_rw [heq]
  have hc' : ContinuousOn (fun z : ℝ × Space => c z.1) (I ×ˢ (univ : Set Space)) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hpair : ContinuousOn (fun z : ℝ × Space => (c z.1, z.2)) (I ×ˢ (univ : Set Space)) :=
    hc'.prodMk continuous_snd.continuousOn
  exact (((ContinuousLinearMap.compL ℝ Space (E × Space) Space).flip
    (ContinuousLinearMap.inr ℝ E Space)).continuous).comp_continuousOn
      ((hF.continuous_fderiv (by simp)).comp_continuousOn hpair)

end NavierStokes
