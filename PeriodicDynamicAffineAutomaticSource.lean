import PeriodicAffineMovingSourceUniformBound
import PeriodicDynamicAffineLateBoundParents

open MeasureTheory Set

namespace NavierStokes

/-- Geometric conditions on a moving test, without a separately assumed
    packet-source bound. -/
structure MovingAffineTestGeometry (duration R L : ℝ)
    (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) : Prop where
  support : ∃ K : Set Space, IsCompact K ∧
    (∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ t)) ∧
    (∀ t ∈ Icc 0 duration, tsupport (Ψ t) ⊆ K) ∧
    ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)) ∧
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) ((Icc 0 duration) ×ˢ (univ : Set Space))
  core : ∀ t ∈ Icc 0 duration, ∀ y ∈ tsupport (Ψ t), ‖e t y‖ ≤ R
  testBound : ∀ t ∈ Icc 0 duration, (∫ y, (‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖)) ≤ L

set_option maxHeartbeats 5000000 in
/-- The common source bound is derived from the frame and test geometry
    before the finite parent universe and the moving tests are chosen. -/
theorem SolvesOn.exists_recurrent_dynamicAffine_automaticBound_parents
    {T ν t₀ b duration θ R E L d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht₀ : t₀ ∈ Ico 0 T) (hb : b < T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ d ∧
      ∀ origin : ℝ, 0 ≤ origin →
      ∃ events : Finset FloorTaylorEvent, events.card ≤ 1 ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 b) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space),
        (∀ active i, i ∈ labels → MovingAffineTestGeometry duration R L e (Ψ active i)) →
        ∀ active i, i ∈ labels → ∀ t ∈ Icc 0 duration,
          2 * d < |∫ τ in (0 : ℝ)..t,
            parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ active i) τ| →
          ∃ x ∈ events, AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  obtain ⟨Λ, hΛ, S, hS, hstage⟩ := hu.exists_recurrent_dynamicAffine_lateBound_parents
    hν hmean ht₀ hb hduration hθ₁ hθ₂ hE hL hd
  refine ⟨Λ, hΛ, S, hS, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, hstage'⟩ := hstage scale hscale
  refine ⟨hreset, ?_⟩
  intro origin horigin
  obtain ⟨B, hB, hsource⟩ := exists_uniform_affineMovingResidualPhysicalTest_sourceBound
    (duration := duration) (origin := origin) (M := M) (E := E) (R := R) (L := L) (ceiling := b)
    scale (hΛ.trans hscale) horigin hE hR hL S hS
  obtain ⟨events, hcard, hparents⟩ := hstage' origin horigin B hB
  refine ⟨events, hcard, ?_⟩
  intro center e hclock hflow hframe ι labels Ψ hgeometry
  have hadmissible : ∀ active i, i ∈ labels →
      MovingAffineTestAdmissible scale origin M duration R L B S center e (Ψ active i) := by
    intro active i hi
    let geom := hgeometry active i hi
    have hsupp : ∃ K : Set Space, IsCompact K ∧ ∀ t ∈ Icc 0 duration,
        ContDiff ℝ 1 (Ψ active i t) ∧ tsupport (Ψ active i t) ⊆ K := by
      obtain ⟨K, hK, hsm, hsupport, _, _⟩ := geom.support
      exact ⟨K, hK, fun t ht => ⟨hsm t ht, hsupport t ht⟩⟩
    exact ⟨geom.support, geom.core, geom.testBound,
      hsource center e (Ψ active i) hframe hsupp geom.core geom.testBound
        (fun t ht => (hclock ht).2)⟩
  exact hparents center e hclock hflow hframe ι labels Ψ hadmissible

end NavierStokes
