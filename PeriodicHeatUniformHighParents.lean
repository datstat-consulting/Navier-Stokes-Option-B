import PeriodicUniformHighSubintervalParents
import PeriodicChargedHighOutputParent
import PeriodicHeatWindowParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- A fixed annular heat registry has a preassigned family of above-floor
    first-hit parents for all of its charged heat records, including records
    whose heat windows start after the registry reset. -/
theorem AnnularHeatInputRegistry.exists_uniform_highOutput_parents
    {T ν r endTime scale ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (stage : AnnularHeatInputRegistry hu r endTime scale ratio d duration)
    (hν : 0 < ν) (hr : 0 ≤ r) (hend : endTime < T)
    (hscale : 0 < scale) (hd : 0 < d) (hduration : 0 < duration) :
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1, scale / 16 ≤ frequencyMagnitude n) ∧
      ∀ {a q : ℝ}, r ≤ a → a < q → q ≤ endTime →
      ∀ (D : Finset WaveVector) (v : WaveVector → ComplexVelocity),
      (∀ k ∈ D, scale ≤ frequencyMagnitude k) → AnnularRecordedHeatInput stage a q D v →
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ Q, z.2 ∈ stage.packets ∧
          z.2.MeetsConvectionSupport (annularCutoffModes (ratio * scale)) D) ∧
        (d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))) ^ 2 ≤
          ∑ z ∈ Q, ‖∫ t in Ioc a q,
            ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
        ∃ second : Bool, ∃ P ⊆ Q, P.Nonempty ∧
          (d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))) ^ 2 / 2 ≤
            ∑ z ∈ P, ‖∫ t in Ioc a q,
              ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
                normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
          ∃ x ∈ events, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
            AffineGlobalParent hu r q x := by
  classical
  let charge := d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))
  let U := ownershipRegistryInputLabels stage.packets
  have hcharge : 0 < charge := by dsimp only [charge]; positivity
  obtain ⟨events, hfloor, hparents⟩ := hu.exists_uniform_aboveFloor_parents_on_subintervals
    (floor := scale / 16) hν hr hend hcharge U
  refine ⟨events, hfloor, ?_⟩
  intro a q hra haq hq D v hband hrecord
  obtain ⟨_, Q, hQ, hmass, _⟩ := hrecord
  have hQU (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : z.2.1 ∈ U ∧ z.2.2 ∈ U :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hQ z hz).1),
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hQ z hz).1)⟩
  have hhigh (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) :
      ownershipInputPacketAboveFloor (scale / 16) z.2.1 ∨
        ownershipInputPacketAboveFloor (scale / 16) z.2.2 :=
    ownershipAboveFloor_input_of_high_convection_output hscale (annularCutoffModes (ratio * scale)) D
      hband z.2 (hQ z hz).2
  obtain ⟨second, P, hPQ, hPmass, x, hx, hcluster, hparent⟩ :=
    hparents hra haq hq Q hQU hhigh hmass
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hPmass
    have hpos : 0 < charge ^ 2 / 2 := by positivity
    exact hpos.not_ge hPmass
  exact ⟨Q, hQ, hmass, second, P, hPQ, hPne, hPmass, x, hx, hcluster, hparent⟩

end NavierStokes
