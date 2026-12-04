import PeriodicChargedHighInputParent
import PeriodicHeatWindowParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A dyadic input packet that reaches above one quarter of a positive
    scale has every mode above one sixteenth of that scale. -/
theorem ownershipInputPacketAboveFloor_of_contact
    {scale : ℝ} (hscale : 0 < scale) (j : OwnershipInputPacketIndex)
    (hcontact : ∃ k ∈ ownershipInputPacketModes j, scale / 4 < frequencyMagnitude k) :
    ownershipInputPacketAboveFloor (scale / 16) j := by
  obtain ⟨k, hk, hkhigh⟩ := hcontact
  intro n hn
  obtain ⟨j₀ | j₁, i⟩ := j
  · have hk₀ : k = 0 := by simpa [ownershipInputPacketModes] using hk
    rw [hk₀, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hkhigh
    linarith only [hscale, hkhigh]
  · have hk' : k ∈ periodicDyadicBandModes (j₁.1 : ℤ) := hk
    change n ∈ periodicDyadicBandModes (j₁.1 : ℤ) at hn
    linarith only [hkhigh, (mem_periodicDyadicBandModes.mp hk').2,
      (mem_periodicDyadicBandModes.mp hn).1]

/-- A high output of a convolution forces one of its two input packets
    entirely above the lower dyadic floor. -/
theorem ownershipAboveFloor_input_of_high_convection_output
    {scale : ℝ} (hscale : 0 < scale) (S D : Finset WaveVector)
    (hD : ∀ k ∈ D, scale ≤ frequencyMagnitude k) (z : OwnershipSpatialSourceIndex)
    (hz : z.MeetsConvectionSupport S D) :
    ownershipInputPacketAboveFloor (scale / 16) z.1 ∨
      ownershipInputPacketAboveFloor (scale / 16) z.2 := by
  obtain ⟨l, hl, m, hm, hsumD⟩ := hz
  have hsum := (hD (l + m) hsumD).trans (frequencyMagnitude_add_le l m)
  by_cases hleft : scale / 4 < frequencyMagnitude l
  · exact Or.inl (ownershipInputPacketAboveFloor_of_contact hscale z.1 ⟨l, (Finset.mem_inter.mp hl).1, hleft⟩)
  · exact Or.inr (ownershipInputPacketAboveFloor_of_contact hscale z.2
      ⟨m, (Finset.mem_inter.mp hm).1, by linarith only [hscale, hsum, le_of_not_gt hleft]⟩)

set_option maxHeartbeats 4000000 in
/-- A charged packet family feeding a high output has an earlier parent
    made solely of above-floor inputs and retaining half the stated
    charge threshold. -/
theorem SolvesOn.exists_aboveFloor_parent_of_charged_highOutput
    {T ν a q d W scale : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ha : 0 ≤ a) (haq : a < q) (hq : q < T)
    (hd : 0 < d) (hW : 0 < W) (hscale : 0 < scale) (S D : Finset WaveVector)
    (hD : ∀ k ∈ D, scale ≤ frequencyMagnitude k) (Q : Finset OwnershipInteractionPacketIndex)
    (hcontact : ∀ z ∈ Q, z.2.MeetsConvectionSupport S D)
    (hbudget : (∫ t in Ioc a q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W)
    (hmass : d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc a q,
      ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) :
    ∃ second : Bool, ∃ P ⊆ Q,
      (∀ z ∈ P, ownershipInputPacketAboveFloor (scale / 16) (if second then z.2.2 else z.2.1)) ∧
      d ^ 2 / 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
      ∃ v : ℝ, let H := P.image fun z => if second then z.2.2 else z.2.1
        (∀ n ∈ ownershipInputClusterModes H, scale / 16 ≤ frequencyMagnitude n) ∧
        AffineGlobalParent hu a q (H, v) := by
  apply hu.exists_aboveFloor_parent_of_charged_pairs ha haq hq hd hW Q
  · exact fun z hz => ownershipAboveFloor_input_of_high_convection_output hscale S D hD z.2 (hcontact z hz)
  · exact hbudget
  · exact hmass

end NavierStokes
