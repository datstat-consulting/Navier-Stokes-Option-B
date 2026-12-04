import PeriodicAffineMovingParentHull
import PeriodicAffineMovingRetained

open MeasureTheory Set

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxHeartbeats 4000000 in
/-- Fix the finite moving-test crossings and their charged parents before
    expanding the receiver hull. -/
theorem exists_affineMovingCrossingHull (ret : RegeneratedRetest regs basePoint)
    {ι : Type*} {origin M duration δ : ℝ}
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hrorigin : r ≤ origin) (hs : s < T) (hduration : 0 ≤ duration) (hδ : 0 < δ)
    (scaleUnit : ℝˣ) (hscale : 0 < (scaleUnit : ℝ))
    (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scaleUnit origin) (Icc 0 duration) (Icc 0 s))
    (hflow : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scaleUnit origin t)))
      ((scaleUnit : ℝ)⁻¹ ^ 2) center frame (Icc 0 duration))
    (labels : Finset ι) (Ψ : ι → ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ i t))
    (hΨsupport : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, tsupport (Ψ i t) ⊆ K)
    (hΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (hDΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2)
      ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (lower upper : ι → ℝ) (hlower : ∀ i ∈ labels, 0 ≤ lower i)
    (hgap : ∀ i ∈ labels, lower i + δ < upper i - δ) (N₀ : ℕ) :
    ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧ ∃ records : Finset (ι × ℝ),
    ∃ events : Finset FloorTaylorEvent, events.card ≤ records.card ∧
      (∀ z ∈ records, ∃ x ∈ events,
        AffineRecordedParent hu r origin (physicalTime scaleUnit origin z.2) M (upper z.1 - δ) S x) ∧
      (∀ x ∈ events, ∃ z ∈ records,
        AffineRecordedParent hu r origin (physicalTime scaleUnit origin z.2) M (upper z.1 - δ) S x) ∧
      (∀ i ∈ labels, ∀ start t : ℝ, start ∈ Icc 0 t → t ≤ duration →
        |∫ v in (0 : ℝ)..start, parabolicAffineMovingLowSourceTrace scaleUnit origin M u center frame (Ψ i) v| ≤ lower i →
        upper i < |∫ v in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scaleUnit origin M u center frame (Ψ i) v| →
        ∃ v ∈ Ioo start t, ∃ x ∈ events, (i, v) ∈ records ∧
          upper i - 2 * δ ≤ |∫ z in (0 : ℝ)..v, parabolicAffineMovingLowSourceTrace scaleUnit origin M u center frame (Ψ i) z| ∧
          physicalTime scaleUnit origin v < physicalTime scaleUnit origin t ∧
          AffineRecordedParent hu r origin (physicalTime scaleUnit origin v) M (upper i - δ) S x) ∧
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
  obtain ⟨S, hS, records, hrecords, hcross⟩ := hu.exists_affineMovingLow_retained_crossings
    hν hmean hM hduration hs hδ scaleUnit center frame hclock hflow labels Ψ K hK
      hΨsmooth hΨsupport hΨ hDΨ lower upper hgap
  have hclock' : MapsTo (physicalTime scaleUnit origin) (Icc 0 duration) (Ico 0 T) := fun t ht =>
    ⟨(hclock ht).1, (hclock ht).2.trans_lt hs⟩
  have hupper (i : ι) (hi : i ∈ labels) : 0 < upper i - δ := by linarith [hlower i hi, hgap i hi]
  have hrecords' (z : ι × ℝ) (hz : z ∈ records) : z.1 ∈ labels ∧ LowerResetUpperHit
      (fun q => |∫ t in (0 : ℝ)..q, parabolicAffineMovingLowFourierTrace S scaleUnit origin M u center frame (Ψ z.1) t|)
      0 duration (lower z.1 + δ) (upper z.1 - δ) z.2 := by
    cases z with
    | mk i v => exact (hrecords i v).mp hz
  obtain ⟨events, hcard, hcover, hsource, Q, hQ, N, hN₀, hN, hhull⟩ :=
    ret.exists_affineMovingGlobalParentHull hν.le hM hr hrorigin hduration scaleUnit hscale S hS center frame labels Ψ K hK
      hΨsmooth hΨsupport hΨ hDΨ (fun i => lower i + δ) (fun i => upper i - δ) hupper hclock' hflow records hrecords' N₀
  have hmono : StrictMono (physicalTime scaleUnit origin) := by
    intro v w hvw
    dsimp only [physicalTime]
    linarith only [mul_lt_mul_of_pos_left hvw (sq_pos_of_pos (inv_pos.mpr hscale))]
  refine ⟨S, hS, records, events, hcard, hcover, hsource, ?_, Q, hQ, N, hN₀, hN, hhull⟩
  intro i hi start t hstart ht hlo hhi
  obtain ⟨v, hv, hvrecord, hvcharge⟩ := hcross i hi start t hstart ht hlo hhi
  obtain ⟨x, hx, hparent⟩ := hcover (i, v) hvrecord
  exact ⟨v, hv, x, hx, hvrecord, hvcharge, hmono hv.2, hparent⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
