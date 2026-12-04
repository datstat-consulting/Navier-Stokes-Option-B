import PeriodicAffinePowerGradientPayment

open Filter MeasureTheory Set

namespace NavierStokes

/-- Power-cutoff coverage expressed in physical gradient energy: each
    crossing is either paid on its detecting interval or has its bounded
    strict parent in the active register. -/
theorem DynamicAffinePowerCoverage.gradientEnergy_sq_or_parent
    {ι : Type*} {T ν origin M duration floor q d bound level cutoff C budget : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {horigin : 0 ≤ origin}
    {scale : ℝˣ} {center : ℝ → Space} {frame : ℝ → Space ≃L[ℝ] Space}
    {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex} {labels : Finset ι}
    {Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space} {events active : Finset FloorTaylorEvent}
    (h : DynamicAffinePowerCoverage (origin := origin) (M := M) (duration := duration)
      (floor := floor) (q := q) (d := d) (bound := bound) (level := level)
      (cutoff := cutoff) (C := C) (budget := budget) hu horigin scale center frame S J labels Ψ events active) :
    ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q →
      3 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
      d ^ 2 * (C * Real.sqrt (scale : ℝ)) ≤
        2 * budget * ∫ z in Ioc origin (physicalTime scale origin t),
          (cellIntegral 0 (gradientSquared (fun x => u (x, z)))) ^ 2 ∨
        ∃ x ∈ events, x ∈ active ∧
          AffinePowerParentData (origin := origin) (M := M) (floor := floor) (d := d) (bound := bound)
            (level := level) (cutoff := cutoff) hu scale S J events t x := by
  intro i hi t ht htime hcross
  rcases h i hi t ht htime hcross with hpay | hparent
  · exact Or.inl hpay.gradientEnergy_sq_payment
  · exact Or.inr hparent

end NavierStokes
