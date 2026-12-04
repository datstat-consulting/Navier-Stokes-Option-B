import PeriodicAffineUniformMovingParent

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3500000 in
/-- Regularity supplies the finite-horizon energy bound needed to preassign
    a first-hit parent for the uniformly bounded moving tests. -/
theorem SolvesOn.exists_affineMoving_uniform_input_parent_of_regular_prefix
    {T ν r horizon d bound M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hprefix : horizon < T) (hd : 0 < d) (hbound : 0 < bound)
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
  obtain ⟨E₀, hE₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hprefix).mono (Icc_subset_Icc_left hr))
  let E := max 1 E₀
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (t : ℝ) (ht : t ∈ Icc r horizon) : cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E := by
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨hr.trans ht.1, ht.2.trans_lt hprefix⟩
    have hnorm := hE₀ t ht
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at hnorm
    exact hnorm.trans (le_max_right _ _)
  exact hu.exists_affineMoving_uniform_input_parent hν hM hr hprefix hd hbound hE hcap S hS

end NavierStokes
