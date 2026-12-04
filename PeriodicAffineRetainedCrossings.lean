import PeriodicAffineRestartedRegistry
import PeriodicAffineFiniteTransposition

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 1800000 in
/-- On an actual restarted chart, a fixed finite Fourier list retains the
    first crossing of every test in a fixed finite family. -/
theorem SolvesOn.exists_restarted_affineLowFourier_records
    {ι : Type*} {T ν r s M E W a b δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hs : s < T) (hδ : 0 < δ) (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (x₀ : Space)
    (hcharts : ShortLowFrequencyCharts ν r s M E W scale u p x₀)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hshort : (scale : ℝ) ^ 2 * (b - a) ≤ W)
    (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i))
    (lower upper : ι → ℝ) (hgap : ∀ i ∈ labels, lower i + δ < upper i - δ) :
    let clock := physicalTime scale a
    let duration := (scale : ℝ) ^ 2 * (b - a)
    ∃ chart : FloorTaylorChart r s ((scale : ℝ)⁻¹), chart.center r = x₀ ∧
    ∃ c : ℝ → Space, ∃ G : ℝ → Space ≃L[ℝ] Space,
      c = chart.center ∘ clock ∧ MapsTo clock (Icc 0 duration) (Icc a b) ∧
      G 0 = ContinuousLinearEquiv.refl ℝ Space ∧
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
        ((scale : ℝ)⁻¹ ^ 2) c G (Icc 0 duration) ∧
      (∀ t ∈ Icc 0 duration, (spatialFrameMatrix (G t).toContinuousLinearMap).det = 1 ∧
        affineFrameEllipticity (G t) < E ∧ ∀ y : Space, HasDerivWithinAt
          (fun q => affineOneForm clock c (parabolicFrame (fun _ => scale) G) u (y, q))
          (periodicLowFrequencyChartMomentum ν M a scale c G u p (y, t)) (Icc 0 duration) t) ∧
      ∃ S : Finset WaveVector, ∃ records : Finset (ι × ℝ),
        (∀ i ∈ labels, ∀ q ∈ Icc 0 duration,
          |(∫ t in (0 : ℝ)..q, parabolicAffineLowSourceTrace scale a M u c G (Ψ i) t) -
            (∫ t in (0 : ℝ)..q, parabolicAffineLowFourierTrace S scale a M u c G (Ψ i) t)| ≤ δ) ∧
        let f (i : ι) (q : ℝ) := |∫ t in (0 : ℝ)..q, parabolicAffineLowSourceTrace scale a M u c G (Ψ i) t|
        let g (i : ι) (q : ℝ) := |∫ t in (0 : ℝ)..q, parabolicAffineLowFourierTrace S scale a M u c G (Ψ i) t|
        (∀ i q, (i, q) ∈ records ↔
          i ∈ labels ∧ LowerResetUpperHit (g i) 0 duration (lower i + δ) (upper i - δ) q) ∧
        ∀ i ∈ labels, ∀ start t : ℝ, start ∈ Icc 0 t → t ≤ duration →
          f i start ≤ lower i → upper i < f i t →
          ∃ q ∈ Ioo start t, (i, q) ∈ records ∧ upper i - 2 * δ ≤ f i q ∧
            clock start < clock q ∧ clock q < clock t := by
  intro clock duration
  have hgap' (i : ι) (hi : i ∈ labels) : lower i < upper i := by linarith [hgap i hi]
  obtain ⟨chart, hcenter, c, G, hc, hmap, hzero, hflow, hmomentum, _, _, _, _⟩ :=
    hu.exists_restarted_affineLowSource_records hν hM hr hs scale hscale x₀ hcharts ha hab hb hshort
      labels Ψ hΨ hΨc lower upper hgap'
  have hduration : 0 ≤ duration := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab)
  have hclock : MapsTo clock (Icc 0 duration) (Icc 0 s) := fun t ht =>
    ⟨hr.trans (ha.trans (hmap ht).1), (hmap ht).2.trans hb⟩
  have hclock' : MapsTo clock (Icc 0 duration) (Ico 0 T) := fun t ht =>
    ⟨(hclock ht).1, (hclock ht).2.trans_lt hs⟩
  obtain ⟨S, herror⟩ := hu.exists_affineLow_uniform_running_fourier_cutoff
    hν hM hduration hs hδ scale c G hclock hflow labels Ψ hΨ hΨc
  obtain ⟨records, hrecords, hcross⟩ := hu.exists_affineLowFourier_crossing_records
    hν hM hduration S scale c G hclock' hflow labels Ψ hΨ hΨc lower upper hgap herror
  have hmono : StrictMono clock := by
    intro v w hvw
    dsimp only [clock, physicalTime]
    linarith only [mul_lt_mul_of_pos_left hvw (sq_pos_of_pos (inv_pos.mpr hscale))]
  refine ⟨chart, hcenter, c, G, hc, hmap, hzero, hflow, hmomentum, S, records, herror, hrecords, ?_⟩
  intro i hi start t hstart ht hlo hhi
  obtain ⟨q, hq, hrecord, hcharge⟩ := hcross i hi start t hstart ht hlo hhi
  exact ⟨q, hq, hrecord, hcharge, hmono hq.1, hmono hq.2⟩

end NavierStokes
