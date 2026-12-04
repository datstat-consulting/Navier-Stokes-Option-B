import PeriodicAffineUniformLowPairWindow

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- On a common short normalized window, every covered affine crossing
    has a charged active parent, uniformly in the root and prefix. -/
theorem SolvesOn.exists_dynamicAffine_chargedParent_uniform_window
    {T ν duration d bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hd : 0 < d) (hbound : 0 < bound) :
    ∃ η > (0 : ℝ), ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → ∀ origin : ℝ, 0 ≤ origin →
    ∀ (M q : ℝ) (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
      (events highEvents active : Finset FloorTaylorEvent)
      (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
      (ι : Type*) (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space),
      q < T →
      DynamicAffineHighLowCoverage (origin := origin) (M := M) (duration := duration)
        (floor := RecurrentBlockBandExit.heatInputFloor scale) (q := q) (d := d) (bound := bound)
        hu scale center frame S J labels Ψ events highEvents active →
      ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, t ≤ η → physicalTime scale origin t ≤ q →
        2 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
        AffineChargedActiveHighParent (origin := origin) (hit := physicalTime scale origin t)
          (M := M) (d := d) (bound := bound) hu S J events highEvents active := by
  obtain ⟨η, hη, hparents⟩ := hu.exists_uniform_affineChargedParent_window hν hd hbound
  refine ⟨η, hη, ?_⟩
  intro scale hscale origin horigin M q S J events highEvents active center frame ι labels Ψ hq hcoverage i hi t ht htη htq hcross
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hcross
      linarith
    · exact h
  exact hparents scale hscale origin horigin t ⟨htpos, htη⟩ (htq.trans_lt hq) M S J events highEvents active
    (hcoverage i hi t ht htq hcross)

end NavierStokes
