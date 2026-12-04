import PeriodicAffineMovingFixedScaleCutoff
import PeriodicDynamicAffineAutomaticSource

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 4200000 in
/-- A fixed root and work level determine one physical parent universe
    before the moving tests and their receiver masks are chosen. -/
theorem SolvesOn.exists_affineMoving_parent_at_fixed_scale
    {T ν r b origin duration M R E L d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hb : b < T) (horigin : r ≤ origin) (hduration : 0 ≤ duration)
    (hM : 1 ≤ M) (hR : 0 ≤ R) (hE : 1 ≤ E) (hL : 0 ≤ L) (hd : 0 < d)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) :
    ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧ ∃ B > (0 : ℝ),
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      events.card ≤ 1 ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 b) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) ((scale : ℝ)⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ Ψ : ℝ → Space → Space, MovingAffineTestGeometry duration R L e Ψ →
      ∀ t ∈ Icc 0 duration,
        2 * d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ τ| →
        ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
          (∀ z ∈ P, z.2 ∈ J ∧
            (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
            (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
          (d / (2 * B)) ^ 2 ≤
            (∑ z ∈ P, ‖∫ q in Ioc origin (physicalTime scale origin t),
              ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin t) z q,
                normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) ∧
          ∃ x ∈ events, x.1 = ownershipInputUniverse J ∧
            AffineGlobalParent hu r (physicalTime scale origin t) x := by
  obtain ⟨S, hS, hcut⟩ := hu.exists_affineMoving_uniform_cutoff_at_fixed_scale hν hmean hb hduration hM hR hE hL hd
    scale hscale
  obtain ⟨B, hB, hsource⟩ := exists_uniform_affineMovingResidualPhysicalTest_sourceBound
    (duration := duration) (origin := origin) (M := M) (E := E) (R := R) (L := L) (ceiling := b)
    scale hscale (hr.trans horigin) hE hR hL S hS
  obtain ⟨J, events, hcard, hparent⟩ :=
    hu.exists_affineMoving_uniform_input_parent_of_regular_prefix hν.le hM hr hb hd hB S hS
  refine ⟨S, hS, B, hB, J, events, hcard, ?_⟩
  intro center e hclock hflow hframe Ψ hgeometry t ht hbad
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := hgeometry.support
  let clock := physicalTime scale origin
  let hit := clock t
  have hscale₀ : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  have ht₀ : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with heq | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hbad
      linarith
    · exact h
  have hhit : origin < hit := by
    dsimp only [hit, clock, physicalTime]
    exact lt_add_of_pos_left _ (mul_pos (sq_pos_of_pos (inv_pos.mpr hscale₀)) ht₀)
  have hn₀ : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hn : normalizedTime scale origin hit = t := by
    dsimp only [hit, clock, normalizedTime, physicalTime]
    field_simp [hscale₀.ne']
    ring
  have hsub : Icc 0 t ⊆ Icc 0 duration := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn center (Icc 0 duration) := fun q hq => (hflow q hq).1.continuousWithinAt
  have he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) :=
    fun q hq => (hflow q hq).2.continuousWithinAt
  have hclock' : MapsTo clock (Icc 0 duration) (Ico 0 T) := fun q hq =>
    ⟨(hclock hq).1, (hclock hq).2.trans_lt hb⟩
  have htrace := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hduration S scale center e hclock'
    hc he Ψ K hK hsupp hΨ hDΨ
  let raw := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ τ
  let approx := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ
  have herror : |raw - approx| ≤ d :=
    hcut origin center e hclock hflow hframe Ψ K hK hsmooth hsupp hΨ hDΨ hgeometry.core hgeometry.testBound t ht
  have habs : |raw| ≤ |raw - approx| + |approx| := by
    simpa only [sub_add_cancel] using abs_add_le (raw - approx) approx
  have hcharge : d ≤ |approx| := by change 2 * d < |raw| at hbad; linarith only [habs, herror, hbad]
  have hfi : Integrable (fun τ => (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ))
      (volume.restrict (Ioc 0 t)) := by
    have hcont := (Complex.continuous_ofReal.comp_continuousOn htrace).mono hsub
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hcharge' : d ≤ |(∫ τ in Ioc 0 t,
      (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re| := by
    have hre : (∫ τ in Ioc 0 t,
        (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re = approx := by
      dsimp only [approx]
      rw [intervalIntegral.integral_of_le ht.1]
      simpa only [Complex.ofReal_re] using (Complex.reCLM.integral_comp_comm hfi).symm
    simpa only [hre] using hcharge
  refine hparent (origin := origin) horigin hhit (hclock ht).2 scale hscale₀ center e Ψ K hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [hn₀, hn] using hc.mono hsub
  · simpa only [hn₀, hn] using he.mono hsub
  · simpa only [hn₀, hn] using fun q hq => hsmooth q (hsub hq)
  · simpa only [hn₀, hn] using fun q hq => hsupp q (hsub hq)
  · simpa only [hn₀, hn] using hΨ.mono (Set.prod_mono hsub Subset.rfl)
  · simpa only [hn₀, hn] using hDΨ.mono (Set.prod_mono hsub Subset.rfl)
  · exact hsource center e Ψ hframe ⟨K, hK, fun q hq => ⟨hsmooth q hq, hsupp q hq⟩⟩
      hgeometry.core hgeometry.testBound (fun q hq => (hclock hq).2) t ht
  · simpa only [hn₀, hn] using hcharge'

end NavierStokes
