import PeriodicDynamicAffineGradientCoverage

open Filter MeasureTheory Set

namespace NavierStokes

/-- At roots at least one, every high-source payment contributes a fixed
    amount to the squared-gradient integral, weighted by the test budget. -/
theorem AffineHighSourcePayment.fixed_gradientEnergy_atom
    {T ν origin d C budget : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {horigin : 0 ≤ origin} {scale : ℝˣ} {t : ℝ}
    (h : AffineHighSourcePayment (d := d) (C := C) (budget := budget) hu horigin scale t)
    (hscale : 1 ≤ (scale : ℝ)) (hC : 2 ≤ C) :
    d ^ 2 ≤ budget * ∫ q in Ioc origin (physicalTime scale origin t),
      (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 := by
  have ha : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  have hsqrt : 1 ≤ Real.sqrt (scale : ℝ) := (Real.le_sqrt zero_le_one ha.le).mpr (by simpa using hscale)
  have hC0 : 0 ≤ C := by linarith
  have hfactor : 2 ≤ C * Real.sqrt (scale : ℝ) := hC.trans (le_mul_of_one_le_right hC0 hsqrt)
  have hleft := mul_le_mul_of_nonneg_left hfactor (sq_nonneg d)
  have hpay := h.gradientEnergy_sq_payment
  nlinarith only [hleft, hpay]

/-- Each covered affine crossing either contributes the fixed
    squared-gradient atom or has a bounded strict parent in the register. -/
theorem DynamicAffinePowerCoverage.fixedGradientAtom_or_parent
    {ι : Type*} {T ν origin M duration floor q d bound level cutoff C budget : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {horigin : 0 ≤ origin}
    {scale : ℝˣ} {center : ℝ → Space} {frame : ℝ → Space ≃L[ℝ] Space}
    {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex} {labels : Finset ι}
    {Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space} {events active : Finset FloorTaylorEvent}
    (h : DynamicAffinePowerCoverage (origin := origin) (M := M) (duration := duration)
      (floor := floor) (q := q) (d := d) (bound := bound) (level := level)
      (cutoff := cutoff) (C := C) (budget := budget) hu horigin scale center frame S J labels Ψ events active)
    (hscale : 1 ≤ (scale : ℝ)) (hC : 2 ≤ C) :
    ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q →
      3 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
      d ^ 2 ≤ budget * ∫ z in Ioc origin (physicalTime scale origin t),
        (cellIntegral 0 (gradientSquared (fun x => u (x, z)))) ^ 2 ∨
      ∃ x ∈ events, x ∈ active ∧
        AffinePowerParentData (origin := origin) (M := M) (floor := floor) (d := d) (bound := bound)
          (level := level) (cutoff := cutoff) hu scale S J events t x := by
  intro i hi t ht htime hcross
  rcases h i hi t ht htime hcross with hpay | hparent
  · exact Or.inl (hpay.fixed_gradientEnergy_atom hscale hC)
  · exact Or.inr hparent

end NavierStokes
