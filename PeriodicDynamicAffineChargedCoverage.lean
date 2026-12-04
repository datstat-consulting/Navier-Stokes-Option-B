import PeriodicAffineChargedActiveParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Once the finite prefix is fixed and the root is large enough, every
    moving affine test crossing covered by the high/low registry has an
    active above-floor parent with its charged subbundle. -/
theorem SolvesOn.exists_dynamicAffineCoverage_chargedParents
    {T ν duration d bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hduration : 0 ≤ duration)
    (hd : 0 < d) (hbound : 0 < bound) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ origin : ℝ, 0 ≤ origin →
    ∀ (M q : ℝ) (J : Finset OwnershipSpatialSourceIndex) (events highEvents active : Finset FloorTaylorEvent)
      (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
      (ι : Type*) (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space),
      q < T →
      DynamicAffineHighLowCoverage (origin := origin) (M := M) (duration := duration)
        (floor := RecurrentBlockBandExit.heatInputFloor scale) (q := q) (d := d) (bound := bound)
        hu scale center frame S J labels Ψ events highEvents active →
      ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q →
        2 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
        AffineChargedActiveHighParent (origin := origin) (hit := physicalTime scale origin t)
          (M := M) (d := d) (bound := bound) hu S J events highEvents active := by
  obtain ⟨Λ, hΛ, hparents⟩ := hu.exists_affineHighLow_chargedActiveParent hν hduration hd hbound S hS
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale origin horigin M q J events highEvents active center frame ι labels Ψ hq hcoverage i hi t ht htq hcross
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hcross
      linarith
    · exact h
  exact hparents scale hscale origin horigin t ⟨htpos, ht.2⟩ (htq.trans_lt hq) M J events highEvents active
    (hcoverage i hi t ht htq hcross)

end NavierStokes
