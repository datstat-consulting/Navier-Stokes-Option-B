import PeriodicDynamicAffineParents
import PeriodicAffineMovingLateBoundParent

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- Choose the source bound after the cutoff and scale; the parent universe
    still precedes every active register and admissible moving test. -/
theorem SolvesOn.exists_recurrent_dynamicAffine_lateBound_parents
    {T ν t₀ b duration θ R E L d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht₀ : t₀ ∈ Ico 0 T) (hb : b < T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ d ∧
      ∀ origin : ℝ, 0 ≤ origin → ∀ B : ℝ, 0 < B →
      ∃ events : Finset FloorTaylorEvent, events.card ≤ 1 ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 b) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space),
        (∀ active i, i ∈ labels → MovingAffineTestAdmissible scale origin M duration R L B S center e (Ψ active i)) →
        ∀ active i, i ∈ labels → ∀ t ∈ Icc 0 duration,
          2 * d < |∫ τ in (0 : ℝ)..t,
            parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ active i) τ| →
          ∃ x ∈ events, AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  obtain ⟨Λ, hΛ, S, hS, hstage⟩ := hu.exists_recurrent_affineMoving_lateBound_parent
    hν hmean ht₀ hb hduration hθ₁ hθ₂ hE hL hd
  refine ⟨Λ, hΛ, S, hS, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, hstage'⟩ := hstage scale hscale
  refine ⟨hreset, ?_⟩
  intro origin horigin B hB
  obtain ⟨J, events, hcard, hparent⟩ := hstage' origin horigin B hB
  refine ⟨events, hcard, ?_⟩
  intro center e hclock hflow hE' ι labels Ψ hadmissible active i hi t ht hbad
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := (hadmissible active i hi).support
  obtain ⟨P, hP, hpacket, hmass, x, hx, hcluster, hglobal⟩ :=
    hparent center e hclock hflow hE' (Ψ active i) K hK hsmooth hsupp hΨ hDΨ
      (hadmissible active i hi).core (hadmissible active i hi).testBound t ht
      ((hadmissible active i hi).sourceBound t ht) hbad
  exact ⟨x, hx, hglobal⟩

end NavierStokes
