import PeriodicAffineMovingSubsetParents
import PeriodicDynamicAffineAutomaticSource
import PeriodicAffineSubsetUniformHorizon

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The reset threshold is independent of the regular prefix. Every
    later dynamic test has a preassigned exact input-cluster parent. -/
theorem SolvesOn.exists_recurrent_dynamicAffine_subset_uniform_horizon
    {T ν t₀ duration θ R E L d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht₀ : t₀ ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∀ b < T, ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ d ∧
      ∀ origin : ℝ, 0 ≤ origin → ∃ bound > (0 : ℝ),
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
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
          ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
            (∀ z ∈ P, z.2 ∈ J ∧
              (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
              (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
            (d / (2 * bound)) ^ 2 ≤
              (∑ z ∈ P, ‖∫ q in Ioc origin (physicalTime scale origin t),
                ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin t) z q,
                  normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) ∧
            ∃ x ∈ events, x.1 = recurrentOwnershipInputs P ∧
              AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  obtain ⟨Λ, hΛ, hprefix⟩ := hu.exists_recurrent_affineMoving_subset_uniform_horizon
    hν hmean ht₀ hduration hθ₁ hθ₂ hE hL hd
  refine ⟨Λ, hΛ, ?_⟩
  intro b hb
  obtain ⟨S, hS, hstage⟩ := hprefix b hb
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, hstage'⟩ := hstage scale hscale
  refine ⟨hreset, ?_⟩
  intro origin horigin
  obtain ⟨bound, hbound, hsource⟩ := exists_uniform_affineMovingResidualPhysicalTest_sourceBound
    (duration := duration) (origin := origin) (M := M) (E := E) (R := R) (L := L) (ceiling := b)
    scale (hΛ.trans hscale) horigin hE hR hL S hS
  obtain ⟨J, events, hparents⟩ := hstage' origin horigin bound hbound
  refine ⟨bound, hbound, J, events, ?_⟩
  intro center e hclock hflow hframe ι labels Ψ hgeometry active i hi t ht hbad
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := (hgeometry active i hi).support
  have hsupp' : ∃ K : Set Space, IsCompact K ∧ ∀ t ∈ Icc 0 duration,
      ContDiff ℝ 1 (Ψ active i t) ∧ tsupport (Ψ active i t) ⊆ K :=
    ⟨K, hK, fun t ht => ⟨hsmooth t ht, hsupp t ht⟩⟩
  have hbound' := hsource center e (Ψ active i) hframe hsupp' (hgeometry active i hi).core
    (hgeometry active i hi).testBound (fun t ht => (hclock ht).2)
  exact hparents center e hclock hflow hframe (Ψ active i) K hK hsmooth hsupp hΨ hDΨ
    (hgeometry active i hi).core (hgeometry active i hi).testBound t ht (hbound' t ht) hbad

end NavierStokes
