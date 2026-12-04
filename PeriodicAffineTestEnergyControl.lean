import PeriodicAffineIntegratedSourceBound

open MeasureTheory Set

namespace NavierStokes

theorem affineResidualTestEnergy_nonneg (E R : ℝ) (Ψ : Space → Space) :
    0 ≤ affineResidualTestEnergy E R Ψ := by
  have hU : 0 ≤ ∫ y, ‖Ψ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hD : 0 ≤ ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold affineResidualTestEnergy
  dsimp only
  positivity

/-- A common integrated spatial-energy budget for a family of moving
    affine tests. -/
structure MovingAffineIntegratedEnergy (duration E R budget : ℝ)
    (Ψ : ℝ → Space → Space) : Prop where
  integrable : IntervalIntegrable (fun t => affineResidualTestEnergy E R (Ψ t)) volume 0 duration
  total_le : (∫ t in Ioc 0 duration, affineResidualTestEnergy E R (Ψ t)) ≤ budget

theorem MovingAffineIntegratedEnergy.prefix_integrable
    {duration E R budget t : ℝ} {Ψ : ℝ → Space → Space}
    (h : MovingAffineIntegratedEnergy duration E R budget Ψ) (hduration : 0 ≤ duration) (ht : t ∈ Icc 0 duration) :
    IntervalIntegrable (fun q => affineResidualTestEnergy E R (Ψ q)) volume 0 t := by
  have hfull := (intervalIntegrable_iff_integrableOn_Ioc_of_le hduration).mp h.integrable
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hfull.mono_set (Ioc_subset_Ioc_right ht.2))

theorem MovingAffineIntegratedEnergy.prefix_le
    {duration E R budget t : ℝ} {Ψ : ℝ → Space → Space}
    (h : MovingAffineIntegratedEnergy duration E R budget Ψ) (hduration : 0 ≤ duration) (ht : t ∈ Icc 0 duration) :
    (∫ q in Ioc 0 t, affineResidualTestEnergy E R (Ψ q)) ≤ budget := by
  have hfull := (intervalIntegrable_iff_integrableOn_Ioc_of_le hduration).mp h.integrable
  exact (setIntegral_mono_set hfull (ae_of_all _ fun q => affineResidualTestEnergy_nonneg E R (Ψ q))
    (.of_forall (Ioc_subset_Ioc_right ht.2))).trans h.total_le

end NavierStokes
