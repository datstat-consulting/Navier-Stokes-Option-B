import PeriodicSecondHeatAugmentedFloorQueue
import PeriodicAffineSourceRegistry

open MeasureTheory Set

namespace NavierStokes

/-- The signed source on a regular chart has the exact, untruncated
    Fourier representation of its compactly supported receiver. -/
theorem SolvesOn.parabolicAffineLowSourceTrace_eq_fourier
    {T ν origin M t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : Space → Space)
    (ht : physicalTime scale origin t ∈ Ico 0 T)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    let w (x : Space) := u (x, physicalTime scale origin t)
    let U := periodicLowFrequencyVelocity M w
    let B := (scale : ℝ)⁻¹ • (e t).toContinuousLinearMap
    let Φ := parabolicAffineLowReceiver scale (e t) U (center t) Ψ
    parabolicAffineLowSourceTrace scale origin M u center e Ψ t =
      ∑ i : Fin 3, (∑' k, velocityFourierCoeff w k i * affineFourierTestCoefficient B (center t) Φ k i).re := by
  intro w U B Φ
  have hU : ContDiff ℝ 1 U := (smooth_periodicLowFrequencyVelocity M w).of_le (by simp)
  have hdiv : ∀ z, spatialDivergence U z = 0 := hu.periodicLowFrequencyVelocity_divergence_zero ht
  simpa only [parabolicAffineLowSourceTrace, w, U, B, Φ] using
    (integral_parabolicAffineLowSource_eq_fourier scale (e t) (hu.smoothPeriodicSolenoidal_slice ht)
      hU hdiv hΨ hΨc (center t))

set_option maxHeartbeats 1200000 in
/-- Every short restarted chart has a finite registry for its exact
    affine-source work; a registered crossing precedes its trigger in
    both normalized and physical time. -/
theorem SolvesOn.exists_restarted_affineLowSource_records
    {ι : Type*} {T ν r s M E W a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hs : s < T) (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (x₀ : Space)
    (hcharts : ShortLowFrequencyCharts ν r s M E W scale u p x₀)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hshort : (scale : ℝ) ^ 2 * (b - a) ≤ W)
    (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i))
    (lower upper : ι → ℝ) (hgap : ∀ i ∈ labels, lower i < upper i) :
    let clock := physicalTime scale a
    let duration := (scale : ℝ) ^ 2 * (b - a)
    ∃ chart : FloorTaylorChart r s ((scale : ℝ)⁻¹), chart.center r = x₀ ∧
    ∃ c : ℝ → Space, ∃ G : ℝ → Space ≃L[ℝ] Space,
      c = chart.center ∘ clock ∧
      MapsTo clock (Icc 0 duration) (Icc a b) ∧ G 0 = ContinuousLinearEquiv.refl ℝ Space ∧
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
        ((scale : ℝ)⁻¹ ^ 2) c G (Icc 0 duration) ∧
      (∀ t ∈ Icc 0 duration, (spatialFrameMatrix (G t).toContinuousLinearMap).det = 1 ∧
        affineFrameEllipticity (G t) < E ∧ ∀ y : Space, HasDerivWithinAt
          (fun q => affineOneForm clock c (parabolicFrame (fun _ => scale) G) u (y, q))
          (periodicLowFrequencyChartMomentum ν M a scale c G u p (y, t)) (Icc 0 duration) t) ∧
      (∀ i ∈ labels, ∀ t ∈ Icc 0 duration,
        let w (x : Space) := u (x, clock t)
        let U := periodicLowFrequencyVelocity M w
        let B := (scale : ℝ)⁻¹ • (G t).toContinuousLinearMap
        let Φ := parabolicAffineLowReceiver scale (G t) U (c t) (Ψ i)
        parabolicAffineLowSourceTrace scale a M u c G (Ψ i) t =
          ∑ j : Fin 3, (∑' k, velocityFourierCoeff w k j * affineFourierTestCoefficient B (c t) Φ k j).re) ∧
      let work (i : ι) (q : ℝ) := |∫ t in (0 : ℝ)..q, parabolicAffineLowSourceTrace scale a M u c G (Ψ i) t|
      ∃ records : Finset (ι × ℝ),
        (∀ i q, (i, q) ∈ records ↔ i ∈ labels ∧ LowerResetUpperHit (work i) 0 duration (lower i) (upper i) q) ∧
        ∀ i ∈ labels, ∀ start t : ℝ, start ∈ Icc 0 t → t ≤ duration →
          work i start ≤ lower i → upper i < work i t →
          ∃ q ∈ Ioo start t, (i, q) ∈ records ∧ clock start < clock q ∧ clock q < clock t := by
  intro clock duration
  obtain ⟨center, F, hcenter, _, hfull, hrestart⟩ := hcharts
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hfull t ht).1.continuousWithinAt
  let chart := FloorTaylorChart.of_center (inv_pos.mpr hscale) center hc
  let c := center ∘ clock
  let G (t : ℝ) := (F a).symm.trans (F (clock t))
  obtain ⟨hmap, hzero, hflow, hmomentum⟩ := hrestart ha hab hb hshort
  have hduration : 0 ≤ duration := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab)
  have hclock : MapsTo clock (Icc 0 duration) (Ico 0 T) := fun t ht =>
    ⟨hr.trans (ha.trans (hmap ht).1), (hmap ht).2.trans_lt (hb.trans_lt hs)⟩
  obtain ⟨records, hrecords, hcross⟩ := hu.exists_affineLowSource_crossing_records
    hν hM hduration scale c G hclock hflow labels Ψ hΨ hΨc lower upper hgap
  have hmono : StrictMono clock := by
    intro v w hvw
    dsimp only [clock, physicalTime]
    linarith only [mul_lt_mul_of_pos_left hvw (sq_pos_of_pos (inv_pos.mpr hscale))]
  have hfourier (i : ι) (hi : i ∈ labels) (t : ℝ) (ht : t ∈ Icc 0 duration) :=
    hu.parabolicAffineLowSourceTrace_eq_fourier (M := M) scale c G (Ψ i) (hclock ht) (hΨ i hi) (hΨc i hi)
  refine ⟨chart, hcenter, c, G, rfl, hmap, hzero, hflow, hmomentum, hfourier, records, hrecords, ?_⟩
  intro i hi start t hstart ht hlo hhi
  obtain ⟨q, hq, hrecord⟩ := hcross i hi start t hstart ht hlo hhi
  exact ⟨q, hq, hrecord, hmono hq.1, hmono hq.2⟩

end NavierStokes
