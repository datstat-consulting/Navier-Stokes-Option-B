import PeriodicAffineParentHull
import PeriodicAffineCrossingOwnership

open MeasureTheory Set

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxHeartbeats 3500000 in
/-- Fix a finite affine test family and install the parents of its
    retained first crossings before constructing the receiver hull. -/
theorem exists_restarted_affineParentHull (ret : RegeneratedRetest regs basePoint)
    {ι : Type*} {M E W a b δ : ℝ} (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hs : s < T) (hδ : 0 < δ) (scaleUnit : ℝˣ) (hscale : 0 < (scaleUnit : ℝ))
    (hcharts : ShortLowFrequencyCharts ν r s M E W scaleUnit u p basePoint)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hshort : (scaleUnit : ℝ) ^ 2 * (b - a) ≤ W)
    (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i))
    (lower upper : ι → ℝ) (hlower : ∀ i ∈ labels, 0 ≤ lower i)
    (hgap : ∀ i ∈ labels, lower i + δ < upper i - δ) (N₀ : ℕ) :
    let clock := physicalTime scaleUnit a
    let duration := (scaleUnit : ℝ) ^ 2 * (b - a)
    ∃ chart : FloorTaylorChart r s ((scaleUnit : ℝ)⁻¹), chart.center r = basePoint ∧
    ∃ c : ℝ → Space, ∃ G : ℝ → Space ≃L[ℝ] Space,
      c = chart.center ∘ clock ∧ MapsTo clock (Icc 0 duration) (Icc a b) ∧
      G 0 = ContinuousLinearEquiv.refl ℝ Space ∧
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
        ((scaleUnit : ℝ)⁻¹ ^ 2) c G (Icc 0 duration) ∧
      ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧ ∃ records : Finset (ι × ℝ),
      ∃ events : Finset FloorTaylorEvent, events.card ≤ records.card ∧
        (∀ z ∈ records, ∃ x ∈ events, AffineRecordedParent hu r a (clock z.2) M (upper z.1 - δ) S x) ∧
        (∀ x ∈ events, ∃ z ∈ records, AffineRecordedParent hu r a (clock z.2) M (upper z.1 - δ) S x) ∧
        (∀ i ∈ labels, ∀ start t : ℝ, start ∈ Icc 0 t → t ≤ duration →
          |∫ v in (0 : ℝ)..start, parabolicAffineLowSourceTrace scaleUnit a M u c G (Ψ i) v| ≤ lower i →
          upper i < |∫ v in (0 : ℝ)..t, parabolicAffineLowSourceTrace scaleUnit a M u c G (Ψ i) v| →
          ∃ v ∈ Ioo start t, ∃ x ∈ events, (i, v) ∈ records ∧
            upper i - 2 * δ ≤ |∫ z in (0 : ℝ)..v, parabolicAffineLowSourceTrace scaleUnit a M u c G (Ψ i) z| ∧
            clock start < clock v ∧ clock v < clock t ∧
            AffineRecordedParent hu r a (clock v) M (upper i - δ) S x) ∧
        ∃ Q ≥ (1 : ℝ), ∃ N : ℕ, N₀ ≤ N ∧ ret.taylorCutoff ≤ N ∧
          (let wide := ret.addSourceEvents events
           ret.events ⊆ wide.events ∧
           (∀ x ∈ events, x ∈ wide.admittedHeatEvents ∨
             ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) ∧
           (∀ k ∈ wide.shells, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N (wide.receiverSignedSection N)) ∧
           ∀ x ∈ events, (∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) →
             ∀ {active : Finset FloorTaylorEvent}, x ∈ active → ∀ {j : OwnershipInputPacketIndex}, j ∈ x.1 →
             ∀ {n : WaveVector}, n ∈ ownershipInputPacketModes j → n ≠ 0 →
             ∀ {k : ℤ}, n ∈ periodicDyadicBandModes k → k ∈ wide.shells ∧ Sum.inr x ∈ wide.hull active k) := by
  intro clock duration
  obtain ⟨chart, hcenter, c, G, hc, hmap, hzero, hflow, _, S, hS, records, hrecords, hcross⟩ :=
    hu.exists_restarted_affineLow_ownership_records hν hmean hM hr hs hδ scaleUnit hscale basePoint hcharts
      ha hab hb hshort labels Ψ hΨ hΨc lower upper hlower hgap
  have hduration : 0 ≤ duration := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab)
  have hclock : MapsTo clock (Icc 0 duration) (Ico 0 T) := fun t ht =>
    ⟨hr.trans (ha.trans (hmap ht).1), (hmap ht).2.trans_lt (hb.trans_lt hs)⟩
  have hupper (i : ι) (hi : i ∈ labels) : 0 < upper i - δ := by linarith [hlower i hi, hgap i hi]
  have hrecords' (z : ι × ℝ) (hz : z ∈ records) : z.1 ∈ labels ∧ LowerResetUpperHit
      (fun q => |∫ t in (0 : ℝ)..q, parabolicAffineLowFourierTrace S scaleUnit a M u c G (Ψ z.1) t|)
      0 duration (lower z.1 + δ) (upper z.1 - δ) z.2 := by
    cases z with
    | mk i v => exact (hrecords i v).mp hz
  obtain ⟨events, hcard, hcover, hsource, Q, hQ, N, hN₀, hN, hhull⟩ :=
    ret.exists_affineGlobalParentHull hν.le hM hr ha hduration scaleUnit hscale S hS c G labels Ψ hΨ hΨc
      (fun i => lower i + δ) (fun i => upper i - δ) hupper hclock hflow records hrecords' N₀
  refine ⟨chart, hcenter, c, G, hc, hmap, hzero, hflow, S, hS, records, events, hcard, hcover, hsource, ?_,
    Q, hQ, N, hN₀, hN, hhull⟩
  intro i hi start t hstart ht hlo hhi
  obtain ⟨v, hv, hvrecord, hvcharge, hbefore, hafter, _⟩ := hcross i hi start t hstart ht hlo hhi
  obtain ⟨x, hx, hparent⟩ := hcover (i, v) hvrecord
  exact ⟨v, hv, x, hx, hvrecord, hvcharge, hbefore, hafter, hparent⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
