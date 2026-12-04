import PeriodicAffineHighTracePayment
import PeriodicAffinePowerGradientPayment

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- A high-input trace charged on a subinterval pays on that same physical
    interval. The moving test still uses the original chart and reset time. -/
theorem SolvesOn.highSecondSource_owned_gradient_payment
    {T ν duration origin M E R L C budget d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hC : 2 ≤ C) (hduration : 0 ≤ duration)
    (horigin : 0 ≤ origin) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, C * (scale : ℝ) * Real.sqrt (scale : ℝ) ≤ frequencyMagnitude k)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hc : ContinuousOn center (Icc 0 duration))
    (he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration))
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 duration) (ht₁ : t₁ ∈ Icc 0 duration) (htt : t₀ < t₁)
    (hd : 0 ≤ d)
    (htrace : d ≤ |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ|) :
    d ^ 2 * (C * Real.sqrt (scale : ℝ)) ≤
      2 * budget * ∫ q in Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁),
        (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 := by
  let a := physicalTime scale origin t₀
  let b := physicalTime scale origin t₁
  let g (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) •
    affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have ha0 : 0 < (scale : ℝ) := zero_lt_one.trans_le ha
  have hC0 : 0 < C := by linarith
  have hden : 0 < C * Real.sqrt (scale : ℝ) := mul_pos hC0 (Real.sqrt_pos.mpr ha0)
  have hSzero : (0 : WaveVector) ∉ S := by
    intro hz
    have h := hS 0 hz
    simp [frequencyMagnitude, waveLengthSq_zero] at h
    have : 0 < C * (scale : ℝ) * Real.sqrt (scale : ℝ) := by positivity
    linarith
  have hnorm (t : ℝ) : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    <;> ring
  have hpa : 0 ≤ a := (hclock ht₀).1
  have hpb : b < T := (hclock ht₁).2
  have hab : a < b := by
    dsimp only [a, b, physicalTime]
    linarith only [mul_lt_mul_of_pos_left htt (sq_pos_of_pos (inv_pos.mpr ha0))]
  have hsub : Icc t₀ t₁ ⊆ Icc 0 duration := fun t ht => ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := geom.support
  have htraceCont := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν hM hduration S scale center e
    hclock hc he Ψ K hK hsupp hΨ hDΨ
  have hWi : Integrable (fun τ => (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ))
      (volume.restrict (Ioc t₀ t₁)) := by
    exact ((Complex.continuous_ofReal.comp_continuousOn (htraceCont.mono hsub)).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hwork : d ≤ |(∫ τ in Ioc (normalizedTime scale origin a) (normalizedTime scale origin b),
      (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re| := by
    rw [show normalizedTime scale origin a = t₀ from hnorm t₀,
      show normalizedTime scale origin b = t₁ from hnorm t₁]
    have hre : (∫ τ in Ioc t₀ t₁,
        (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re =
        ∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ := by
      rw [intervalIntegral.integral_of_le htt.le]
      simpa only [Complex.ofReal_re] using (Complex.reCLM.integral_comp_comm hWi).symm
    rw [hre]
    exact htrace
  have hsub' : Icc (normalizedTime scale origin a) (normalizedTime scale origin b) ⊆ Icc 0 duration := by
    simpa only [show normalizedTime scale origin a = t₀ from hnorm t₀,
      show normalizedTime scale origin b = t₁ from hnorm t₁] using hsub
  obtain ⟨hgLocal, hpair⟩ := hu.affineMovingResidual_physical_charge hν hM hpa hab hpb scale ha0 S hSzero
    center e Ψ K hK (hc.mono hsub') (he.mono hsub') (fun q hq => hsmooth q (hsub' hq))
    (fun q hq => hsupp q (hsub' hq)) (hΨ.mono (Set.prod_mono hsub' Subset.rfl))
    (hDΨ.mono (Set.prod_mono hsub' Subset.rfl)) hwork
  have hmap : MapsTo (normalizedTime scale origin) (Icc origin b) (Icc 0 duration) := by
    intro q hq
    have hz : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
    exact ⟨hz.symm.trans_le (normalizedTime_monotone scale origin hq.1),
      ((normalizedTime_monotone scale origin hq.2).trans_eq (hnorm t₁)).trans ht₁.2⟩
  have hgPrefix : MemLp g 2 (ownershipTimeMeasure origin b) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := M) scale S center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul
      (((scale : ℝ) : ℂ) ^ 2)
  have hμ : ownershipTimeMeasure a b ≤ ownershipTimeMeasure origin b := by
    apply Measure.restrict_mono _ le_rfl
    intro q hq
    exact ⟨(by simpa [a, physicalTime] using mul_nonneg (sq_nonneg ((scale : ℝ)⁻¹)) ht₀.1 : origin ≤ a).trans_lt hq.1, hq.2⟩
  have hnormle : ‖hgLocal.toLp g‖ ≤ ‖hgPrefix.toLp g‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hgPrefix.eLpNorm_lt_top.ne (eLpNorm_mono_measure g hμ)
  have htest := norm_sq_affineMovingHighSecondPhysicalTest_le_powerCutoff scale ha hM hMscale hE hR hlarge
    hC hduration S hS center e Ψ hframe hdet geom energy ht₁ hgPrefix
  have htestLocal : ‖hgLocal.toLp g‖ ^ 2 ≤ 2 / (C * Real.sqrt (scale : ℝ)) * budget :=
    (pow_le_pow_left₀ (norm_nonneg _) hnormle 2).trans htest
  have hF := hu.memLp_physicalPeriodicSource hpa hpb
  have hpair' : d ≤ ‖hgLocal.toLp g‖ * ‖hF.toLp F‖ :=
    hpair.trans (hu.norm_integral_inner_physicalSource_le hpa hpb g hgLocal)
  have hsquared : d ^ 2 ≤ ‖hgLocal.toLp g‖ ^ 2 * ‖hF.toLp F‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hd hpair' 2
  have hbound := hsquared.trans (mul_le_mul_of_nonneg_right htestLocal (sq_nonneg ‖hF.toLp F‖))
  have hmul := mul_le_mul_of_nonneg_right hbound hden.le
  have heq : (2 / (C * Real.sqrt (scale : ℝ)) * budget * ‖hF.toLp F‖ ^ 2) *
      (C * Real.sqrt (scale : ℝ)) = 2 * budget * ‖hF.toLp F‖ ^ 2 := by
    field_simp [hden.ne']
  rw [heq, hu.physicalSourceTime_norm_sq_eq_gradientEnergy_sq hpa hpb] at hmul
  exact hmul

end NavierStokes
