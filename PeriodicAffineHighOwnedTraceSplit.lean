import PeriodicAffineHighOwnedPayment
import PeriodicAffineHighTraceSplit

open Filter MeasureTheory Set
open scoped Classical

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- On a charged subinterval, either the low second-input trace retains
    charge or the high second-input trace pays on that same interval. -/
theorem SolvesOn.affineTrace_lowCutoff_or_owned_gradient_payment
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
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 duration) (ht₁ : t₁ ∈ Icc 0 duration) (htt : t₀ < t₁)
    (hd : 0 < d)
    (htrace : 2 * d < |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ|) :
    let cutoff := C * (scale : ℝ) * Real.sqrt (scale : ℝ)
    let low := S.filter (fun k => frequencyMagnitude k < cutoff)
    d < |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace low scale origin M u center e Ψ τ| ∨
      d ^ 2 * (C * Real.sqrt (scale : ℝ)) ≤
        2 * budget * ∫ q in Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁),
          (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 := by
  classical
  intro cutoff low
  let high := S.filter (fun k => ¬ frequencyMagnitude k < cutoff)
  have hhigh (k : WaveVector) (hk : k ∈ high) : cutoff ≤ frequencyMagnitude k :=
    le_of_not_gt (Finset.mem_filter.mp hk).2
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  have hsub : Icc t₀ t₁ ⊆ Icc 0 duration := fun t ht => ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩
  have hcontLow := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν hM hduration low scale center e
    hclock hc he Ψ K hK hsupp hΨ hDΨ
  have hcontHigh := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν hM hduration high scale center e
    hclock hc he Ψ K hK hsupp hΨ hDΨ
  have hIntLow : IntervalIntegrable (parabolicAffineMovingLowFourierTrace low scale origin M u center e Ψ)
      volume t₀ t₁ := (hcontLow.mono hsub).intervalIntegrable_of_Icc htt.le
  have hIntHigh : IntervalIntegrable (parabolicAffineMovingLowFourierTrace high scale origin M u center e Ψ)
      volume t₀ t₁ := (hcontHigh.mono hsub).intervalIntegrable_of_Icc htt.le
  have hsum : (∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ) =
      (∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace low scale origin M u center e Ψ τ) +
        ∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace high scale origin M u center e Ψ τ := by
    rw [← intervalIntegral.integral_add hIntLow hIntHigh]
    apply intervalIntegral.integral_congr
    intro τ hτ
    exact (parabolicAffineMovingLowFourierTrace_filter_split S (fun k => frequencyMagnitude k < cutoff)
      scale origin M u center e Ψ τ).symm
  by_cases hlargeHigh : d ≤ |∫ τ in t₀..t₁,
      parabolicAffineMovingLowFourierTrace high scale origin M u center e Ψ τ|
  · right
    exact hu.highSecondSource_owned_gradient_payment hν scale ha hM hMscale hE hR hlarge hC hduration
      horigin high hhigh center e Ψ hclock hc he hframe hdet geom energy ht₀ ht₁ htt hd.le hlargeHigh
  · left
    have htriangle := abs_add_le (∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace low scale origin M u center e Ψ τ)
      (∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace high scale origin M u center e Ψ τ)
    rw [hsum] at htrace
    linarith only [htrace, htriangle, lt_of_not_ge hlargeHigh]

end NavierStokes
