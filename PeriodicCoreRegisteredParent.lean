import PeriodicCoreBackwardRegisteredCrossing
import PeriodicChargedHighOutputParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- If an input packet meets an annular core, its whole dyadic band lies
    above a fixed fraction of the core's lower frequency. -/
theorem ownershipInputPacketAboveFloor_of_core_contact
    {scale : ℝ} (hscale : 0 < scale) (O : Finset WaveVector)
    (hO : ∀ k ∈ O, scale ≤ frequencyMagnitude k) (j : OwnershipInputPacketIndex)
    (hcontact : (ownershipInputPacketModes j ∩ O).Nonempty) :
    ownershipInputPacketAboveFloor (scale / 16) j := by
  obtain ⟨k, hk⟩ := hcontact
  refine ownershipInputPacketAboveFloor_of_contact hscale j ⟨k, (Finset.mem_inter.mp hk).1, ?_⟩
  have hfreq := hO k (Finset.mem_inter.mp hk).2
  linarith

/-- A charged core packet bundle has an earlier above-floor input parent.
    Both original input packets meet the core; no output-frequency support
    is imposed on the transposed two-input test. -/
theorem SolvesOn.exists_aboveFloor_parent_of_charged_core_pairs
    {T ν a q d W scale : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ha : 0 ≤ a) (haq : a < q) (hq : q < T)
    (hd : 0 < d) (hW : 0 < W) (hscale : 0 < scale) (O : Finset WaveVector)
    (hO : ∀ k ∈ O, scale ≤ frequencyMagnitude k) (Q : Finset OwnershipInteractionPacketIndex)
    (hcontact : ∀ z ∈ Q, (ownershipInputPacketModes z.2.1 ∩ O).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ O).Nonempty)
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
  apply hu.exists_aboveFloor_parent_of_charged_pairs ha haq hq hd hW Q ?_ hbudget hmass
  intro z hz
  exact Or.inl (ownershipInputPacketAboveFloor_of_core_contact hscale O hO z.2.1 (hcontact z hz).1)

end NavierStokes
