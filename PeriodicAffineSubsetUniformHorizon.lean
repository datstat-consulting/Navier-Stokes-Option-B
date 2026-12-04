import PeriodicAffineMovingLateBoundParent
import PeriodicUniformInputSubsetParents
import PeriodicAffineMovingParentUniformHorizon

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- A root threshold fixed before the regular prefix leads to parents for
    exactly the input clusters used by the later moving tests. -/
theorem SolvesOn.exists_recurrent_affineMoving_subset_uniform_horizon
    {T ν t₀ duration θ R E L d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht₀ : t₀ ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∀ b < T, ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ d ∧
      ∀ origin : ℝ, 0 ≤ origin → ∀ bound : ℝ, 0 < bound →
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 b) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ (Ψ : ℝ → Space → Space) (K : Set Space), IsCompact K →
        (∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ t)) →
        (∀ t ∈ Icc 0 duration, tsupport (Ψ t) ⊆ K) →
        ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)) →
        ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)) →
        (∀ t ∈ Icc 0 duration, ∀ y ∈ tsupport (Ψ t), ‖e t y‖ ≤ R) →
        (∀ t ∈ Icc 0 duration, (∫ y, (‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖)) ≤ L) →
      ∀ t ∈ Icc 0 duration,
        (∀ hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
          affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
          2 (ownershipTimeMeasure origin (physicalTime scale origin t)),
          ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
            affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ≤ bound) →
        2 * d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ τ| →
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
  classical
  obtain ⟨Λ, hΛ, hprefix⟩ := hu.exists_recurrent_affineMoving_parent_uniform_horizon
    hν hmean ht₀ hduration hθ₁ hθ₂ hE hL hd
  refine ⟨Λ, hΛ, ?_⟩
  intro b hb
  obtain ⟨S, hS, hstage⟩ := hprefix b hb
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, hstage'⟩ := hstage scale hscale
  refine ⟨hreset, ?_⟩
  intro origin horigin bound hbound
  obtain ⟨J, oldEvents, _, hcharged⟩ := hstage' origin horigin bound hbound
  obtain ⟨E₀, hE₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hb).mono (Icc_subset_Icc_left horigin))
  let C := max 1 E₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (q : ℝ) (hq : q ∈ Icc origin b) :
      cellIntegral 0 (gradientSquared (fun x => u (x, q))) ≤ C := by
    have hclock : physicalTime 1 0 q = q := by simp [physicalTime]
    have hreg : physicalTime 1 0 q ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨horigin.trans hq.1, hq.2.trans_lt hb⟩
    have hnorm := hE₀ q hq
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at hnorm
    exact hnorm.trans (le_max_right _ _)
  have hlevel : 0 < d / (2 * bound) := div_pos hd (mul_pos (by norm_num) hbound)
  obtain ⟨events, hparents⟩ := hu.exists_uniform_ownership_subset_parents
    horigin hb hlevel hC J hcap
  refine ⟨J, events, ?_⟩
  intro center e hclock hflow hframe Ψ K hK hsmooth hsupp hΨ hDΨ hcore htest t ht hnorm hbad
  obtain ⟨P, hPne, hP, hmass, _⟩ := hcharged center e hclock hflow hframe Ψ K hK hsmooth hsupp
    hΨ hDΨ hcore htest t ht hnorm hbad
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hbad
      linarith
    · exact h
  have hscale0 : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hscale)
  have hphysical : origin < physicalTime scale origin t := by
    dsimp only [physicalTime]
    have h := mul_pos (sq_pos_of_pos (inv_pos.mpr hscale0)) htpos
    linarith
  obtain ⟨x, hx, hcluster, hparent⟩ := hparents le_rfl hphysical (hclock ht).2 P
    (fun z hz => (hP z hz).1) hmass
  exact ⟨P, hPne, hP, hmass, x, hx, hcluster, hparent⟩

end NavierStokes
