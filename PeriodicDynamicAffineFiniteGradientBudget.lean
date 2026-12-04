import PeriodicDynamicAffineGradientCoverage

open Filter MeasureTheory Set

namespace NavierStokes

/-- A high-source payment is bounded above by the total squared-gradient
    integral whenever that integral is finite on the lifespan. -/
theorem AffineHighSourcePayment.le_total_gradientBudget
    {T ν origin d C budget : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {horigin : 0 ≤ origin} {scale : ℝˣ} {t : ℝ}
    (h : AffineHighSourcePayment (d := d) (C := C) (budget := budget) hu horigin scale t)
    (hbudget : 0 ≤ budget)
    (hglobal : IntegrableOn (fun q => (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2)
      (Ioc 0 T)) :
    d ^ 2 * (C * Real.sqrt (scale : ℝ)) ≤
      2 * budget * ∫ q in Ioc 0 T, (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 := by
  have hpay := h.gradientEnergy_sq_payment
  obtain ⟨hT, _⟩ := h
  have hsub : Ioc origin (physicalTime scale origin t) ⊆ Ioc 0 T := by
    intro q hq
    exact ⟨horigin.trans_lt hq.1, hq.2.trans hT.le⟩
  have hint : (∫ q in Ioc origin (physicalTime scale origin t),
        (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2) ≤
      ∫ q in Ioc 0 T, (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 :=
    setIntegral_mono_set hglobal (ae_of_all _ fun _ => sq_nonneg _) (.of_forall hsub)
  exact hpay.trans (mul_le_mul_of_nonneg_left hint (by positivity))

/-- Once the root exceeds the finite squared-gradient budget threshold,
    every covered crossing has its bounded strict parent in the register. -/
theorem DynamicAffinePowerCoverage.parents_of_finite_gradientBudget
    {ι : Type*} {T ν origin M duration floor q d bound level cutoff C budget : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {horigin : 0 ≤ origin}
    {scale : ℝˣ} {center : ℝ → Space} {frame : ℝ → Space ≃L[ℝ] Space}
    {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex} {labels : Finset ι}
    {Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space} {events active : Finset FloorTaylorEvent}
    (h : DynamicAffinePowerCoverage (origin := origin) (M := M) (duration := duration)
      (floor := floor) (q := q) (d := d) (bound := bound) (level := level)
      (cutoff := cutoff) (C := C) (budget := budget) hu horigin scale center frame S J labels Ψ events active)
    (hbudget : 0 ≤ budget)
    (hglobal : IntegrableOn (fun z => (cellIntegral 0 (gradientSquared (fun x => u (x, z)))) ^ 2)
      (Ioc 0 T))
    (hroot : 2 * budget * ∫ z in Ioc 0 T, (cellIntegral 0 (gradientSquared (fun x => u (x, z)))) ^ 2 <
      d ^ 2 * (C * Real.sqrt (scale : ℝ))) :
    ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q →
      3 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
      ∃ x ∈ events, x ∈ active ∧
        AffinePowerParentData (origin := origin) (M := M) (floor := floor) (d := d) (bound := bound)
          (level := level) (cutoff := cutoff) hu scale S J events t x := by
  intro i hi t ht htime hcross
  rcases h i hi t ht htime hcross with hpay | hparent
  · exact ((not_le_of_gt hroot) (hpay.le_total_gradientBudget hbudget hglobal)).elim
  · exact hparent

end NavierStokes
