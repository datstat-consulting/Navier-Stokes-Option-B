import PeriodicAffineTwoLowUniformPairing
import PeriodicAffineMovingPhysicalCharge

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The complete moving Fourier trace is controlled by the corresponding
    physical source pairing on its ownership interval. -/
theorem SolvesOn.abs_integral_affineMovingFourierTrace_le_physicalPairing
    {T ν origin M duration R L t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (horigin : 0 ≤ origin) (hduration : 0 ≤ duration)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hc : ContinuousOn center (Icc 0 duration))
    (he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration))
    (geom : MovingAffineTestGeometry duration R L e Ψ) (ht : t ∈ Icc 0 duration) :
    |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| ≤
      ‖∫ q in Ioc origin (physicalTime scale origin t),
        ⟪(((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q,
          normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ := by
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · subst t
    simp only [intervalIntegral.integral_same, abs_zero]
    exact norm_nonneg _
  obtain ⟨K, hK, hΨsmooth, hΨsupport, hΨ, hDΨ⟩ := geom.support
  have hmono : StrictMono (physicalTime scale origin) := by
    intro x y hxy
    dsimp only [physicalTime]
    linarith only [mul_lt_mul_of_pos_left hxy (sq_pos_of_pos (inv_pos.mpr hscale))]
  have hzero : physicalTime scale origin 0 = origin := by simp [physicalTime]
  have hphysical : origin < physicalTime scale origin t := hzero.symm.trans_lt (hmono ht0)
  have hn0 : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnt : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [hscale.ne']; ring
  let G := ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ
  have htrace := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν hM hduration S scale center e hclock hc he
    Ψ K hK hΨsupport hΨ hDΨ
  have hWi : Integrable (fun τ => (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ))
      (volume.restrict (Ioc 0 t)) := by
    have hcont := (Complex.continuous_ofReal.comp_continuousOn htrace).mono (Icc_subset_Icc_right ht.2)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hre : (∫ τ in Ioc 0 t, (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re = G := by
    dsimp only [G]
    rw [intervalIntegral.integral_of_le ht0.le]
    simpa only [Complex.ofReal_re] using (Complex.reCLM.integral_comp_comm hWi).symm
  have hwork : |G| ≤ |(∫ τ in Ioc (normalizedTime scale origin origin)
      (normalizedTime scale origin (physicalTime scale origin t)),
      (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re| := by
    rw [hn0, hnt, hre]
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
  exact (hu.affineMovingResidual_physical_charge hν hM horigin hphysical (hclock ht).2 scale hscale S hS
    center e Ψ K hK hc' he' hΨsmooth' hΨsupport' hΨ' hDΨ' hwork).2

end NavierStokes
