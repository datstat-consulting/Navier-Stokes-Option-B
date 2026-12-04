import PeriodicAffineGradientBudgetRoot

open MeasureTheory Set

namespace NavierStokes

/-- Under a finite global squared-gradient budget, one root threshold
    excludes every high-source payment, uniformly in the interval origin. -/
theorem SolvesOn.exists_no_highSourcePayment_of_finiteGradientBudget
    {T ν d C budget : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hbudget : 0 ≤ budget) (hd : 0 < d) (hC : 0 < C)
    (hglobal : IntegrableOn (fun z => (cellIntegral 0 (gradientSquared (fun x => u (x, z)))) ^ 2)
      (Ioc 0 T)) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ (origin : ℝ) (horigin : 0 ≤ origin) (t : ℝ),
      ¬ AffineHighSourcePayment (d := d) (C := C) (budget := budget) hu horigin scale t := by
  obtain ⟨Λ, hΛ, hroot⟩ := exists_affineGradientBudget_rootThreshold u hbudget hd hC
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale origin horigin t hpay
  exact (not_le_of_gt (hroot scale hscale)) (hpay.le_total_gradientBudget hbudget hglobal)

end NavierStokes
