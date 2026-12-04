import PeriodicAffineHighTracePayment

open Filter MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- Splitting a finite second-input Fourier list splits its affine trace. -/
theorem parabolicAffineMovingLowFourierTrace_filter_split
    (S : Finset WaveVector) (P : WaveVector → Prop) [DecidablePred P]
    (scale : ℝˣ) (origin M : ℝ) (u : Velocity)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (t : ℝ) :
    parabolicAffineMovingLowFourierTrace (S.filter P) scale origin M u center e Ψ t +
      parabolicAffineMovingLowFourierTrace (S.filter fun k => ¬ P k) scale origin M u center e Ψ t =
      parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t := by
  unfold parabolicAffineMovingLowFourierTrace parabolicAffineLowFourierTrace
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.add_re]
  exact congrArg Complex.re (Finset.sum_filter_add_sum_filter_not S P _)

set_option maxHeartbeats 8000000 in
/-- A charged affine trace either retains half its charge below the
    power cutoff, or its high second-input part pays in the physical
    source L² norm. -/
theorem SolvesOn.affineTrace_lowCutoff_or_highSourcePayment
    {T ν duration origin M E R L C budget d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hC : 2 ≤ C) (hduration : 0 ≤ duration)
    (horigin : 0 ≤ origin) (S : Finset WaveVector)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hc : ContinuousOn center (Icc 0 duration))
    (he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration))
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ) {t : ℝ} (ht : t ∈ Icc 0 duration)
    (hd : 0 < d)
    (htrace : 2 * d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ|) :
    let cutoff := C * (scale : ℝ) * Real.sqrt (scale : ℝ)
    let low := S.filter (fun k => frequencyMagnitude k < cutoff)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let hF := hu.memLp_physicalPeriodicSource horigin (hclock ht).2
    d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace low scale origin M u center e Ψ τ| ∨
      d ^ 2 * (C * Real.sqrt (scale : ℝ)) ≤ 2 * budget * ‖hF.toLp F‖ ^ 2 := by
  classical
  intro cutoff low F hF
  let high := S.filter (fun k => ¬ frequencyMagnitude k < cutoff)
  have hhigh (k : WaveVector) (hk : k ∈ high) : cutoff ≤ frequencyMagnitude k :=
    le_of_not_gt (Finset.mem_filter.mp hk).2
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  have hcontLow := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν hM hduration low scale center e
    hclock hc he Ψ K hK hsupp hΨ hDΨ
  have hcontHigh := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν hM hduration high scale center e
    hclock hc he Ψ K hK hsupp hΨ hDΨ
  have hIntLow : IntervalIntegrable (parabolicAffineMovingLowFourierTrace low scale origin M u center e Ψ)
      volume 0 t := (hcontLow.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hIntHigh : IntervalIntegrable (parabolicAffineMovingLowFourierTrace high scale origin M u center e Ψ)
      volume 0 t := (hcontHigh.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hsum : (∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ) =
      (∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace low scale origin M u center e Ψ τ) +
        ∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace high scale origin M u center e Ψ τ := by
    rw [← intervalIntegral.integral_add hIntLow hIntHigh]
    apply intervalIntegral.integral_congr
    intro τ hτ
    exact (parabolicAffineMovingLowFourierTrace_filter_split S (fun k => frequencyMagnitude k < cutoff)
      scale origin M u center e Ψ τ).symm
  by_cases hlargeHigh : d ≤ |∫ τ in (0 : ℝ)..t,
      parabolicAffineMovingLowFourierTrace high scale origin M u center e Ψ τ|
  · right
    exact hu.highSecondSource_payment_of_fourierTrace hν scale ha hM hMscale hE hR hlarge hC hduration
      horigin high hhigh center e Ψ hclock hc he hframe hdet geom energy ht hd.le hlargeHigh
  · left
    have htriangle := abs_add_le (∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace low scale origin M u center e Ψ τ)
      (∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace high scale origin M u center e Ψ τ)
    rw [hsum] at htrace
    linarith only [htrace, htriangle, lt_of_not_ge hlargeHigh]

end NavierStokes
