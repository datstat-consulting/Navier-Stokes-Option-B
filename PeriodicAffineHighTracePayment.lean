import PeriodicAffineHighSourcePayment
import PeriodicAffineTwoLowTracePairing

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- A high-second-input affine Fourier trace with charge `d` forces a
    source L² payment at the `C * scale^(3/2)` input cutoff. -/
theorem SolvesOn.highSecondSource_payment_of_fourierTrace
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
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ) {t : ℝ} (ht : t ∈ Icc 0 duration)
    (hd : 0 ≤ d)
    (htrace : d ≤ |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ|) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let hF := hu.memLp_physicalPeriodicSource horigin (hclock ht).2
    d ^ 2 * (C * Real.sqrt (scale : ℝ)) ≤ 2 * budget * ‖hF.toLp F‖ ^ 2 := by
  intro F hF
  have ha0 : 0 < (scale : ℝ) := zero_lt_one.trans_le ha
  have hC0 : 0 < C := by linarith
  have hcutoff : 0 < C * (scale : ℝ) * Real.sqrt (scale : ℝ) := by positivity
  have hSzero : (0 : WaveVector) ∉ S := by
    intro hz
    have h := hS 0 hz
    simp [frequencyMagnitude, waveLengthSq_zero] at h
    linarith
  have hnorm0 : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnormt : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    <;> ring
  have hmap : MapsTo (normalizedTime scale origin) (Icc origin (physicalTime scale origin t)) (Icc 0 duration) := by
    intro q hq
    exact ⟨hnorm0.symm.trans_le (normalizedTime_monotone scale origin hq.1),
      ((normalizedTime_monotone scale origin hq.2).trans_eq hnormt).trans ht.2⟩
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  have hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t)) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := M) scale S center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul
      (((scale : ℝ) : ℂ) ^ 2)
  have htrace' := hu.abs_integral_affineMovingFourierTrace_le_physicalPairing hν hM horigin hduration
    scale ha0 S hSzero center e Ψ hclock hc he geom ht
  exact hu.highSecondSource_payment_of_pairing scale ha hM hMscale hE hR hlarge hC hduration horigin
    S hS center e Ψ hframe hdet geom energy ht (hclock ht).2 hg hd (htrace.trans htrace')

end NavierStokes
