import PeriodicAffineUniformPacketRegistry
import PeriodicAffineMovingPhysicalCharge

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3500000 in
/-- The packet list can be chosen before the moving affine test, provided
    all tests obey the stated source norm bound and use the same Fourier support. -/
theorem SolvesOn.exists_affineMoving_uniform_ownership_charge
    {T ν horizon d bound M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hprefix : horizon < T) (hd : 0 < d) (hbound : 0 < bound)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ {a q origin : ℝ}, 0 ≤ a → a < q → q ≤ horizon →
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
          ∑ z ∈ P, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  classical
  obtain ⟨J, hJ⟩ := hu.exists_affineMoving_uniform_packetRegistry hprefix hd hbound S
  refine ⟨J, ?_⟩
  intro a q origin ha haq hq scale hscale center e Ψ K hK hc he hΨsmooth hΨsupport hΨ hDΨ g hnorm hwork
  obtain ⟨hg, hcharge⟩ := hu.affineMovingResidual_physical_charge hν hM ha haq (hq.trans_lt hprefix)
    scale hscale S hS center e Ψ K hK hc he hΨsmooth hΨsupport hΨ hDΨ hwork
  obtain ⟨P, hP, hmass⟩ := hJ ha haq hq scale center e Ψ (((scale : ℝ) : ℂ) ^ 2) hg (hnorm hg) hcharge
  have hne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hmass
    have : 0 < d / (2 * bound) := div_pos hd (mul_pos (by norm_num) hbound)
    nlinarith [sq_pos_of_pos this]
  exact ⟨P, hne, hP, hmass⟩

end NavierStokes
