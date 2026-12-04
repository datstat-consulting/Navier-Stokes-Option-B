import CutoffSecondDirectionalDerivative

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The cutoff metric Laplacian varies continuously with the inverse frame
    and spatial position on a regular chart interval. -/
theorem continuousOn_metricCutoffLaplacian_chart
    {a b : ℝ} (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b)) :
    ContinuousOn (fun q : ℝ × V => metricCutoffLaplacian (F q.1) χ (chart q.2))
      (Icc a b ×ˢ univ) := by
  let J := Icc a b ×ˢ (univ : Set V)
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hχ'' : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)) := hχ'.fderiv_right (by simp)
  have hsecond : Continuous (fderiv ℝ (fderiv ℝ χ)) := hχ''.continuous
  have hχ2 : ContinuousOn (fun q : ℝ × V => fderiv ℝ (fderiv ℝ χ) (chart q.2)) J :=
    hsecond.comp_continuousOn (chart.continuous.comp_continuousOn continuous_snd.continuousOn)
  have hInv : ContinuousOn (fun q : ℝ × V => (F q.1).symm.toContinuousLinearMap) J :=
    hFinv.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hsum : ContinuousOn (fun q : ℝ × V => ∑ i : Fin 3,
      (fderiv ℝ (fderiv ℝ χ) (chart q.2) ((F q.1).symm (basis i))) ((F q.1).symm (basis i))) J := by
    apply continuousOn_finset_sum
    intro i _
    have hd : ContinuousOn (fun q : ℝ × V => (F q.1).symm (basis i)) J :=
      hInv.clm_apply continuousOn_const
    exact (hχ2.clm_apply hd).clm_apply hd
  apply hsum.congr
  intro q _
  unfold metricCutoffLaplacian
  apply Finset.sum_congr rfl
  intro i _
  exact cutoff_second_directional_eq_fderiv_fderiv χ hχ (chart q.2) ((F q.1).symm (basis i))

end NavierStokes
