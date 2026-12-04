import PeriodicAffineFiniteFamilyParent
import PeriodicAffineMovingCutoff

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- A fixed finite family of true moving affine residuals shares a
    preassigned physical first-hit parent at any above-tolerance time. -/
theorem SolvesOn.exists_affineMoving_finiteFamily_source_parent
    {ι : Type*} {T ν origin M duration d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hM : 1 ≤ M) (horigin : 0 ≤ origin) (hduration : 0 ≤ duration) (hd : 0 < d)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hflow : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc 0 duration))
    (labels : Finset ι) (Ψ : ι → ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ i t))
    (hΨsupport : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, tsupport (Ψ i t) ⊆ K)
    (hΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (hDΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2)
      ((Icc 0 duration) ×ˢ (univ : Set Space))) :
    ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧ ∃ bound > (0 : ℝ),
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      events.card ≤ 1 ∧ ∀ i ∈ labels, ∀ t ∈ Icc 0 duration,
      2 * d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ i) τ| →
      ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
        (d / (2 * bound)) ^ 2 ≤
          (∑ z ∈ P, ‖∫ q in Ioc origin (physicalTime scale origin t),
            ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin t) z q,
              normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) ∧
        ∃ x ∈ events, x.1 = ownershipInputUniverse J ∧
          AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  classical
  let b := physicalTime scale origin duration
  have hb : b < T := (hclock ⟨hduration, le_rfl⟩).2
  have hclock' : MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 b) := by
    intro t ht
    exact ⟨(hclock ht).1, physicalTime_monotone scale origin ht.2⟩
  have hc : ContinuousOn center (Icc 0 duration) := fun t ht => (hflow t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc 0 duration) :=
    fun t ht => (hflow t ht).2.continuousWithinAt
  obtain ⟨S, hS, hcut⟩ := hu.exists_affineMovingLow_uniform_zeroFree_cutoff hν hmean hM hduration hb hd
    scale center e hclock' hflow labels Ψ K hK hΨsmooth hΨsupport hΨ hDΨ
  have hn0 : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnd : normalizedTime scale origin b = duration := by
    dsimp only [b, normalizedTime, physicalTime]
    field_simp [hscale.ne']; ring
  have hc' : ContinuousOn center (Icc (normalizedTime scale origin origin) (normalizedTime scale origin b)) := by
    simpa only [hn0, hnd] using hc
  have he' : ContinuousOn (fun t => (e t).toContinuousLinearMap)
      (Icc (normalizedTime scale origin origin) (normalizedTime scale origin b)) := by
    simpa only [hn0, hnd] using he
  have hΨsmooth' : ∀ i ∈ labels, ∀ t ∈ Icc (normalizedTime scale origin origin) (normalizedTime scale origin b), ContDiff ℝ 1 (Ψ i t) := by
    simpa only [hn0, hnd] using hΨsmooth
  have hΨsupport' : ∀ i ∈ labels, ∀ t ∈ Icc (normalizedTime scale origin origin) (normalizedTime scale origin b), tsupport (Ψ i t) ⊆ K := by
    simpa only [hn0, hnd] using hΨsupport
  have hΨ' : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2)
      ((Icc (normalizedTime scale origin origin) (normalizedTime scale origin b)) ×ˢ (univ : Set Space)) := by
    simpa only [hn0, hnd] using hΨ
  have hDΨ' : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2)
      ((Icc (normalizedTime scale origin origin) (normalizedTime scale origin b)) ×ˢ (univ : Set Space)) := by
    simpa only [hn0, hnd] using hDΨ
  obtain ⟨bound, hbound, J, events, hcard, hparent⟩ := hu.exists_affineMoving_finiteFamily_parent
    hν.le hM horigin hb hd scale hscale S hS center e hc' he' labels Ψ K hK hΨsmooth' hΨsupport' hΨ' hDΨ'
  refine ⟨S, hS, bound, hbound, J, events, hcard, ?_⟩
  intro i hi t ht hbad
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hbad
      linarith
    · exact h
  have hmono : StrictMono (physicalTime scale origin) := by
    intro x y hxy
    dsimp only [physicalTime]
    linarith only [mul_lt_mul_of_pos_left hxy (sq_pos_of_pos (inv_pos.mpr hscale))]
  have hzero : physicalTime scale origin 0 = origin := by simp [physicalTime]
  have hphysical : origin < physicalTime scale origin t := hzero.symm.trans_lt (hmono ht0)
  have htb : physicalTime scale origin t ≤ b := physicalTime_monotone scale origin ht.2
  have hnt : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [hscale.ne']; ring
  let F := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ i) τ
  let G := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ i) τ
  have htriangle : |F| ≤ |F - G| + |G| := by
    calc
      |F| = |(F - G) + G| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  have hFourier : d ≤ |G| := by
    have happrox := hcut i hi t ht
    change |F - G| ≤ d at happrox
    change 2 * d < |F| at hbad
    linarith
  have htrace := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hduration S scale center e hclock hc he
    (Ψ i) K hK (hΨsupport i hi) (hΨ i hi) (hDΨ i hi)
  have hWi : Integrable (fun τ => (parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ i) τ : ℂ))
      (volume.restrict (Ioc 0 t)) := by
    have hcont := (Complex.continuous_ofReal.comp_continuousOn htrace).mono (Icc_subset_Icc_right ht.2)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hre : (∫ τ in Ioc 0 t, (parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ i) τ : ℂ)).re = G := by
    dsimp only [G]
    rw [intervalIntegral.integral_of_le ht0.le]
    simpa only [Complex.ofReal_re] using (Complex.reCLM.integral_comp_comm hWi).symm
  have hwork : d ≤ |(∫ τ in Ioc (normalizedTime scale origin origin)
      (normalizedTime scale origin (physicalTime scale origin t)),
      (parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ i) τ : ℂ)).re| := by
    rw [hn0, hnt, hre]
    exact hFourier
  exact hparent i hi le_rfl hphysical htb hwork

end NavierStokes
