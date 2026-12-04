import PeriodicAffineMovingParentRegistry
import PeriodicAffineParentHull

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
/-- The preassigned parents of moving affine crossings fit in a finite
    expanded hull; below-floor parents remain explicit. -/
theorem exists_affineMovingGlobalParentHull (ret : RegeneratedRetest regs basePoint)
    {ι : Type*} {origin M duration : ℝ} (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hrorigin : r ≤ origin) (hduration : 0 ≤ duration)
    (scaleUnit : ℝˣ) (hscale : 0 < (scaleUnit : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space) (labels : Finset ι)
    (Ψ : ι → ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ i t))
    (hΨsupport : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, tsupport (Ψ i t) ⊆ K)
    (hΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (hDΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2)
      ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (lower upper : ι → ℝ) (hupper : ∀ i ∈ labels, 0 < upper i)
    (hclock : MapsTo (physicalTime scaleUnit origin) (Icc 0 duration) (Ico 0 T))
    (hflow : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scaleUnit origin t)))
      ((scaleUnit : ℝ)⁻¹ ^ 2) center frame (Icc 0 duration))
    (records : Finset (ι × ℝ))
    (hrecords : ∀ z ∈ records, z.1 ∈ labels ∧ LowerResetUpperHit
      (fun q => |∫ t in (0 : ℝ)..q, parabolicAffineMovingLowFourierTrace S scaleUnit origin M u center frame (Ψ z.1) t|)
      0 duration (lower z.1) (upper z.1) z.2) (N₀ : ℕ) :
    ∃ events : Finset FloorTaylorEvent, events.card ≤ records.card ∧
      (∀ z ∈ records, ∃ x ∈ events,
        AffineRecordedParent hu r origin (physicalTime scaleUnit origin z.2) M (upper z.1) S x) ∧
      (∀ x ∈ events, ∃ z ∈ records,
        AffineRecordedParent hu r origin (physicalTime scaleUnit origin z.2) M (upper z.1) S x) ∧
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
  obtain ⟨events, hcard, hcover, hsource, Q, hQ, hfreq⟩ := hu.exists_affineMovingGlobalParentRegistry
    hν hM hr hrorigin hduration scaleUnit hscale S hS center frame labels Ψ K hK hΨsmooth hΨsupport hΨ hDΨ
      lower upper hupper hclock hflow records hrecords
  obtain ⟨N, hN₀, hN, hceiling⟩ := ret.exists_receiver_cutoff N₀ Q
  have hceiling' : 2 * Q ≤ periodicDyadicScale (N : ℤ) := by linarith
  refine ⟨events, hcard, hcover, hsource, Q, hQ, N, hN₀, hN, ?_⟩
  refine ⟨ret.events_subset_addSourceEvents events, ?_, ?_, ?_⟩
  · intro x hx
    exact ret.addSourceEvents_admitted_or_below events hx
  · intro k hk
    exact ret.band_subset_addSourceEvents_retainedInput events hfreq hN hceiling' hk
  · intro x hx hfloor active hactive j hj n hn hnzero k hk
    exact ret.addSourceEvents_band_has_trace events hx hfloor hactive hj hn hnzero hk

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
