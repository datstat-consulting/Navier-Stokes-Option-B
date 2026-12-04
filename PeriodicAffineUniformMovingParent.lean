import PeriodicUniformInputParent

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3500000 in
/-- A single preassigned physical first-hit parent covers all charged moving
    tests with the specified support and uniform bounds. -/
theorem SolvesOn.exists_affineMoving_uniform_input_parent
    {T ν r horizon d bound M E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hprefix : horizon < T) (hd : 0 < d) (hbound : 0 < bound) (hE : 0 < E)
    (hcap : ∀ t ∈ Icc r horizon, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent, events.card ≤ 1 ∧
      ∀ {a q origin : ℝ}, r ≤ a → a < q → q ≤ horizon →
      ∀ (scale : ℝˣ), 0 < (scale : ℝ) →
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
        (K : Set Space), IsCompact K →
      ContinuousOn center (Icc (normalizedTime scale origin a) (normalizedTime scale origin q)) →
      ContinuousOn (fun t => (e t).toContinuousLinearMap)
        (Icc (normalizedTime scale origin a) (normalizedTime scale origin q)) →
      (∀ t ∈ Icc (normalizedTime scale origin a) (normalizedTime scale origin q), ContDiff ℝ 1 (Ψ t)) →
      (∀ t ∈ Icc (normalizedTime scale origin a) (normalizedTime scale origin q), tsupport (Ψ t) ⊆ K) →
      ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2)
        ((Icc (normalizedTime scale origin a) (normalizedTime scale origin q)) ×ˢ (univ : Set Space)) →
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2)
        ((Icc (normalizedTime scale origin a) (normalizedTime scale origin q)) ×ˢ (univ : Set Space)) →
      let g := fun t => (((scale : ℝ) : ℂ) ^ 2) •
        affineMovingResidualPhysicalTest scale origin M S center e Ψ t
      (∀ hg : MemLp g 2 (ownershipTimeMeasure a q), ‖hg.toLp g‖ ≤ bound) →
      d ≤ |(∫ τ in Ioc (normalizedTime scale origin a) (normalizedTime scale origin q),
        (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
        (d / (2 * bound)) ^ 2 ≤
          (∑ z ∈ P, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) ∧
        ∃ x ∈ events, x.1 = ownershipInputUniverse J ∧ AffineGlobalParent hu r q x := by
  classical
  obtain ⟨J, hJ⟩ := hu.exists_affineMoving_uniform_ownership_charge hν hM hprefix hd hbound S hS
  have hd' : 0 < d / (2 * bound) := div_pos hd (mul_pos (by norm_num) hbound)
  obtain ⟨events, hcard, hparents⟩ := hu.exists_uniform_ownership_input_parent hr hprefix hd' hE J hcap
  refine ⟨J, events, hcard, ?_⟩
  intro a q origin hra haq hq scale hscale center e Ψ K hK hc he hΨsmooth hΨsupport hΨ hDΨ g hnorm hwork
  obtain ⟨P, hne, hP, hmass⟩ := hJ (hr.trans hra) haq hq scale hscale center e Ψ K hK hc he
    hΨsmooth hΨsupport hΨ hDΨ hnorm hwork
  obtain ⟨x, hx, hxcluster, hxparent⟩ := hparents hra haq hq P (fun z hz => (hP z hz).1) hmass
  exact ⟨P, hne, hP, hmass, x, hx, hxcluster, hxparent⟩

end NavierStokes
