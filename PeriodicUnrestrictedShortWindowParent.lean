import PeriodicUnrestrictedL2SourceCoverage
import PeriodicRegisteredWindowResolution

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- On uniformly short parabolic windows, the preassigned source registry
    and saturated high-input resolution produce an active strict parent for
    every charged L² source test. -/
theorem SolvesOn.exists_uniform_unrestrictedSource_active_parent
    {T ν reset charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hreset : 0 ≤ reset)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    let d := charge / (4 * bound)
    ∃ η > (0 : ℝ), ∀ scale ≥ (1 : ℝ), ∀ (horizon level current start finish : ℝ)
      (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent),
      UnrestrictedPhysicalL2SourceCoverage hu horizon charge bound J →
      RegisteredHighWindowResolution (reset := reset) (scale := scale) (d := d / Real.sqrt 2)
        (level := level) hu J events active current →
      reset ≤ start → start < finish → finish ≤ current → finish ≤ horizon → finish < T →
      scale ^ 2 * (finish - start) ≤ η →
      ∀ (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure start finish)),
        ‖hG.toLp G‖ ≤ bound →
        charge ≤ |∫ t in Ioc start finish, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ packets : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ packets, j.2 ∈ J) ∧ d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
        ∃ second : Bool, ∃ P ⊆ packets,
          d ^ 2 / 4 ≤ affineBundleChargeSq hu start finish P ∧
          ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
            AffineStrictParentAtLevel hu reset finish level x := by
  intro d
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨η, hη, hparent⟩ := hu.exists_uniform_registeredWindow_active_parent hν hreset hd
  refine ⟨η, hη, ?_⟩
  intro scale hscale horizon level current start finish J events active hsource hresolution
    hstart hinterval hcurrent hhorizon hfinish hwindow G hG hnorm hwork
  obtain ⟨packets, hlabels, hmass⟩ := hsource (hreset.trans hstart) hinterval hhorizon G hG hnorm hwork
  have hmass' : d ^ 2 ≤ affineBundleChargeSq hu start finish packets := hmass
  obtain ⟨second, P, hP, hPmass, x, hx, hxactive, hxP, hstrict⟩ :=
    hparent scale hscale level current start finish J events active hresolution
      hstart hinterval hcurrent hfinish hwindow packets hlabels hmass'
  exact ⟨packets, hlabels, hmass', second, P, hP, hPmass, x, hx, hxactive, hxP, hstrict⟩

end NavierStokes
