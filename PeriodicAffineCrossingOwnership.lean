import PeriodicAffineOwnershipCharge
import PeriodicAffineZeroMode

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3500000 in
/-- Each retained affine crossing on a restarted chart carries a finite,
    physically supported ownership-packet bundle before its trigger. -/
theorem SolvesOn.exists_restarted_affineLow_ownership_records
    {ι : Type*} {T ν r s M E W a b δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hs : s < T) (hδ : 0 < δ) (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (x₀ : Space)
    (hcharts : ShortLowFrequencyCharts ν r s M E W scale u p x₀)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hshort : (scale : ℝ) ^ 2 * (b - a) ≤ W)
    (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i))
    (lower upper : ι → ℝ) (hlower : ∀ i ∈ labels, 0 ≤ lower i)
    (hgap : ∀ i ∈ labels, lower i + δ < upper i - δ) :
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
      ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧ ∃ records : Finset (ι × ℝ),
        let f (i : ι) (q : ℝ) := |∫ t in (0 : ℝ)..q, parabolicAffineLowSourceTrace scale a M u c G (Ψ i) t|
        let g (i : ι) (q : ℝ) := |∫ t in (0 : ℝ)..q, parabolicAffineLowFourierTrace S scale a M u c G (Ψ i) t|
        (∀ i q, (i, q) ∈ records ↔
          i ∈ labels ∧ LowerResetUpperHit (g i) 0 duration (lower i + δ) (upper i - δ) q) ∧
        ∀ i ∈ labels, ∀ start t : ℝ, start ∈ Icc 0 t → t ≤ duration →
          f i start ≤ lower i → upper i < f i t →
          ∃ v ∈ Ioo start t, (i, v) ∈ records ∧ upper i - 2 * δ ≤ f i v ∧
            clock start < clock v ∧ clock v < clock t ∧
            ∃ bound > (0 : ℝ), ∃ P : Finset OwnershipInteractionPacketIndex,
              P.Nonempty ∧
              (∀ z ∈ P, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
                (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
              (upper i - δ) ^ 2 / 2 ≤ bound ^ 2 *
                ∑ z ∈ P, ‖∫ zt in Ioc a (clock v),
                  ⟪ownershipInteractionPacketAtom (r := a) (s := clock v) z zt,
                    normalizedFourierSourceAt hu zero_lt_one 0 zt⟫_ℂ‖ ^ 2 := by
  intro clock duration
  have hgap' (i : ι) (hi : i ∈ labels) : lower i < upper i := by linarith [hgap i hi]
  obtain ⟨chart, hcenter, c, G, hc, hmap, hzero, hflow, hmomentum, _, _, _, _⟩ :=
    hu.exists_restarted_affineLowSource_records hν.le hM hr hs scale hscale x₀ hcharts ha hab hb hshort
      labels Ψ hΨ hΨc lower upper hgap'
  have hduration : 0 ≤ duration := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab)
  have hclock : MapsTo clock (Icc 0 duration) (Icc 0 s) := fun t ht =>
    ⟨hr.trans (ha.trans (hmap ht).1), (hmap ht).2.trans hb⟩
  have hclock' : MapsTo clock (Icc 0 duration) (Ico 0 T) := fun t ht =>
    ⟨(hclock ht).1, (hclock ht).2.trans_lt hs⟩
  have hc' : ContinuousOn c (Icc 0 duration) := fun t ht => (hflow t ht).1.continuousWithinAt
  have hG' : ContinuousOn (fun t => (G t).toContinuousLinearMap) (Icc 0 duration) :=
    fun t ht => (hflow t ht).2.continuousWithinAt
  obtain ⟨S, hS, herror⟩ := hu.exists_affineLow_uniform_running_zeroFree_cutoff hν hmean hM hduration hs hδ
    scale c G hclock hflow labels Ψ hΨ hΨc
  obtain ⟨records, hrecords, hcross⟩ := hu.exists_affineLowFourier_crossing_records
    hν.le hM hduration S scale c G hclock' hflow labels Ψ hΨ hΨc lower upper hgap herror
  have hmono : StrictMono clock := by
    intro v w hvw
    dsimp only [clock, physicalTime]
    linarith only [mul_lt_mul_of_pos_left hvw (sq_pos_of_pos (inv_pos.mpr hscale))]
  have hclockZero : clock 0 = a := by simp [clock, physicalTime]
  refine ⟨chart, hcenter, c, G, hc, hmap, hzero, hflow, hmomentum, S, hS, records, hrecords, ?_⟩
  intro i hi start t hstart ht hlo hhi
  obtain ⟨v, hv, hrecord, hcharge⟩ := hcross i hi start t hstart ht hlo hhi
  have hv0 : 0 < v := hstart.1.trans_lt hv.1
  have hvduration : v ≤ duration := hv.2.le.trans ht
  have hvI : v ∈ Icc 0 duration := ⟨hv0.le, hvduration⟩
  have hphys : a < clock v := by rw [← hclockZero]; exact hmono hv0
  have hphysT : clock v < T := (hmap hvI).2.trans_lt (hb.trans_lt hs)
  have hd : 0 < upper i - δ := by linarith [hlower i hi, hgap i hi]
  have htrace := hu.continuousOn_parabolicAffineLowFourierTrace hν.le hM hduration S scale c G hclock' hc' hG' (hΨ i hi) (hΨc i hi)
  have hWi : Integrable (fun τ => (parabolicAffineLowFourierTrace S scale a M u c G (Ψ i) τ : ℂ))
      (volume.restrict (Ioc 0 v)) := by
    have hcont := (Complex.continuous_ofReal.comp_continuousOn htrace).mono (Icc_subset_Icc_right hvduration)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hre : (∫ τ in Ioc 0 v, (parabolicAffineLowFourierTrace S scale a M u c G (Ψ i) τ : ℂ)).re =
      ∫ τ in (0 : ℝ)..v, parabolicAffineLowFourierTrace S scale a M u c G (Ψ i) τ := by
    rw [intervalIntegral.integral_of_le hv0.le]
    simpa only [Complex.ofReal_re] using (Complex.reCLM.integral_comp_comm hWi).symm
  have hrecordLevel : |∫ τ in (0 : ℝ)..v, parabolicAffineLowFourierTrace S scale a M u c G (Ψ i) τ| = upper i - δ :=
    ((hrecords i v).mp hrecord).2.2.1
  have hn0 : normalizedTime scale a a = 0 := by simp [normalizedTime]
  have hnv : normalizedTime scale a (clock v) = v := by
    dsimp only [clock, normalizedTime, physicalTime]
    field_simp [hscale.ne']; ring
  have hwork : upper i - δ ≤ |(∫ τ in Ioc (normalizedTime scale a a) (normalizedTime scale a (clock v)),
      (parabolicAffineLowFourierTrace S scale a M u c G (Ψ i) τ : ℂ)).re| := by
    rw [hn0, hnv, hre, hrecordLevel]
  have hcv : ContinuousOn c (Icc (normalizedTime scale a a) (normalizedTime scale a (clock v))) := by
    simpa only [hn0, hnv] using hc'.mono (Icc_subset_Icc_right hvduration)
  have hGv : ContinuousOn (fun t => (G t).toContinuousLinearMap)
      (Icc (normalizedTime scale a a) (normalizedTime scale a (clock v))) := by
    simpa only [hn0, hnv] using hG'.mono (Icc_subset_Icc_right hvduration)
  obtain ⟨bound, hbound, P, hne, hP, hmass⟩ := hu.exists_affineResidual_ownership_charge
    hν.le hM (hr.trans ha) hphys hphysT hd scale hscale S hS c G (Ψ i) (hΨ i hi) (hΨc i hi) hcv hGv hwork
  exact ⟨v, hv, hrecord, hcharge, hmono hv.1, hmono hv.2, bound, hbound, P, hne, hP, hmass⟩

end NavierStokes
