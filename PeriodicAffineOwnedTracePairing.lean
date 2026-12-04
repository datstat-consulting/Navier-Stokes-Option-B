import PeriodicAffineTwoLowTracePairing

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- A moving Fourier trace on a normalized subinterval has the same
    charge bound as its physical source pairing on the corresponding interval. -/
theorem SolvesOn.affineMovingFourierTrace_owned_physicalPairing
    {T ν origin M duration R L t₀ t₁ d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hduration : 0 ≤ duration) (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hc : ContinuousOn center (Icc 0 duration))
    (he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration))
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (ht₀ : t₀ ∈ Icc 0 duration) (ht₁ : t₁ ∈ Icc 0 duration) (htt : t₀ < t₁)
    (htrace : d ≤ |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ|) :
    MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
      2 (ownershipTimeMeasure (physicalTime scale origin t₀) (physicalTime scale origin t₁)) ∧
    d ≤ ‖∫ q in Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁),
      ⟪(((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q,
        normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ := by
  let a := physicalTime scale origin t₀
  let b := physicalTime scale origin t₁
  have hnorm (t : ℝ) : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    <;> ring
  have hpa : 0 ≤ a := (hclock ht₀).1
  have hpb : b < T := (hclock ht₁).2
  have hab : a < b := by
    dsimp only [a, b, physicalTime]
    linarith only [mul_lt_mul_of_pos_left htt (sq_pos_of_pos (inv_pos.mpr hscale))]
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
  exact hu.affineMovingResidual_physical_charge hν hM hpa hab hpb scale hscale S hS
    center e Ψ K hK (hc.mono hsub') (he.mono hsub') (fun q hq => hsmooth q (hsub' hq))
    (fun q hq => hsupp q (hsub' hq)) (hΨ.mono (Set.prod_mono hsub' Subset.rfl))
    (hDΨ.mono (Set.prod_mono hsub' Subset.rfl)) hwork

end NavierStokes
