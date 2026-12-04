import PeriodicAffineMovingUniformCutoff
import PeriodicAffineMovingUniformHorizon

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 5500000 in
/-- The root threshold is fixed before the regular prefix; its Fourier
    list and source parents are selected before the moving test. -/
theorem SolvesOn.exists_recurrent_affineMoving_parent_uniform_horizon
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
      ∀ origin : ℝ, 0 ≤ origin → ∀ B : ℝ, 0 < B →
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
        events.card ≤ 1 ∧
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
            affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ≤ B) →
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
          AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  classical
  obtain ⟨Λ, hΛ, hprefix⟩ := hu.exists_recurrent_affineMoving_cutoff_uniform_horizon hν hmean ht₀ hduration
    hθ₁ hθ₂ hE hL hd
  refine ⟨Λ, hΛ, ?_⟩
  intro b hb
  obtain ⟨S, hS, hcut⟩ := hprefix b hb
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, happrox⟩ := hcut scale hscale
  have hscale' : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hscale)
  have hM : 1 ≤ M := Real.one_le_rpow (hΛ.trans hscale) (by linarith)
  refine ⟨hreset, ?_⟩
  intro origin horigin B hB
  obtain ⟨J, events, hcard, hparent⟩ := hu.exists_affineMoving_uniform_input_parent_of_regular_prefix
    hν.le hM horigin hb hd hB S hS
  refine ⟨J, events, hcard, ?_⟩
  intro center e hclock hflow hE' Ψ K hK hΨsmooth hΨsupport hΨ hDΨ hcore hL' t ht hnorm hbad
  have hclockT : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T) :=
    fun q hq => ⟨(hclock hq).1, (hclock hq).2.trans_lt hb⟩
  have hc : ContinuousOn center (Icc 0 duration) := fun q hq => (hflow q hq).1.continuousWithinAt
  have he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) :=
    fun q hq => (hflow q hq).2.continuousWithinAt
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hbad
      linarith
    · exact h
  have hmono : StrictMono (physicalTime scale origin) := by
    intro x y hxy
    dsimp only [physicalTime]
    linarith only [mul_lt_mul_of_pos_left hxy (sq_pos_of_pos (inv_pos.mpr hscale'))]
  have hzero : physicalTime scale origin 0 = origin := by simp [physicalTime]
  have hphysical : origin < physicalTime scale origin t := hzero.symm.trans_lt (hmono ht0)
  have hn0 : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnt : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [hscale'.ne']; ring
  let F := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ τ
  let G := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ
  have htriangle : |F| ≤ |F - G| + |G| := by
    calc
      |F| = |(F - G) + G| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  have hFourier : d ≤ |G| := by
    have herror := happrox origin hclock center e hflow hE' Ψ K hK hΨsmooth hΨsupport hΨ hDΨ hcore hL' t ht
    change |F - G| ≤ d at herror
    change 2 * d < |F| at hbad
    linarith
  have htrace := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hduration S scale center e hclockT hc he
    Ψ K hK hΨsupport hΨ hDΨ
  have hWi : Integrable (fun τ => (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ))
      (volume.restrict (Ioc 0 t)) := by
    have hcont := (Complex.continuous_ofReal.comp_continuousOn htrace).mono (Icc_subset_Icc_right ht.2)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hre : (∫ τ in Ioc 0 t, (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re = G := by
    dsimp only [G]
    rw [intervalIntegral.integral_of_le ht0.le]
    simpa only [Complex.ofReal_re] using (Complex.reCLM.integral_comp_comm hWi).symm
  have hwork : d ≤ |(∫ τ in Ioc (normalizedTime scale origin origin)
      (normalizedTime scale origin (physicalTime scale origin t)),
      (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re| := by
    rw [hn0, hnt, hre]
    exact hFourier
  have hsub : Icc 0 t ⊆ Icc 0 duration := Icc_subset_Icc_right ht.2
  have hsubProd : (Icc 0 t ×ˢ (univ : Set Space)) ⊆ (Icc 0 duration ×ˢ (univ : Set Space)) :=
    Set.prod_mono hsub Subset.rfl
  have hc' : ContinuousOn center (Icc (normalizedTime scale origin origin)
      (normalizedTime scale origin (physicalTime scale origin t))) := by simpa only [hn0, hnt] using hc.mono hsub
  have he' : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc (normalizedTime scale origin origin)
      (normalizedTime scale origin (physicalTime scale origin t))) := by simpa only [hn0, hnt] using he.mono hsub
  have hΨsmooth' : ∀ q ∈ Icc (normalizedTime scale origin origin)
      (normalizedTime scale origin (physicalTime scale origin t)), ContDiff ℝ 1 (Ψ q) := by
    simpa only [hn0, hnt] using fun q hq => hΨsmooth q (hsub hq)
  have hΨsupport' : ∀ q ∈ Icc (normalizedTime scale origin origin)
      (normalizedTime scale origin (physicalTime scale origin t)), tsupport (Ψ q) ⊆ K := by
    simpa only [hn0, hnt] using fun q hq => hΨsupport q (hsub hq)
  have hΨ' : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2)
      ((Icc (normalizedTime scale origin origin) (normalizedTime scale origin (physicalTime scale origin t))) ×ˢ (univ : Set Space)) := by
    simpa only [hn0, hnt] using hΨ.mono hsubProd
  have hDΨ' : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2)
      ((Icc (normalizedTime scale origin origin) (normalizedTime scale origin (physicalTime scale origin t))) ×ˢ (univ : Set Space)) := by
    simpa only [hn0, hnt] using hDΨ.mono hsubProd
  exact hparent le_rfl hphysical (hclock ht).2 scale hscale' center e Ψ K hK hc' he'
    hΨsmooth' hΨsupport' hΨ' hDΨ' hnorm hwork

end NavierStokes
