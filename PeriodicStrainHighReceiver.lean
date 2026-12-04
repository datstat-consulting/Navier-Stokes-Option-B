import PeriodicStrainUniformHighParents
import PeriodicReceiverSourceExpansion

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {exit : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : exit.RegeneratedInputRegistries b payment} {basePoint : Space}

/-- A charged strain-generated high-input record is admitted by the
    receiver obtained by inserting its preassigned parent family. -/
theorem StrainHeatHighParentRecord.exists_in_expanded_receiver
    {heatScale ratio d duration a q : ℝ} {D : Finset WaveVector}
    (ret : RegeneratedRetest regs basePoint)
    (stage : AnnularHeatInputRegistry hu r s heatScale ratio d duration)
    (parents : Finset FloorTaylorEvent)
    (hfloor : ∀ x ∈ parents, ∀ n ∈ ownershipInputClusterModes x.1,
      heatInputFloor scale ≤ frequencyMagnitude n)
    (hrecord : StrainHeatHighParentRecord stage parents a q D) :
    ∃ x ∈ (ret.addSourceEvents parents).events,
      x ∈ parents ∧ AffineGlobalParent hu r q x ∧
      ∃ Q : Finset OwnershipInteractionPacketIndex, ∃ second : Bool, ∃ P ⊆ Q, P.Nonempty ∧
        (∀ z ∈ Q, z.2 ∈ stage.packets ∧
          z.2.MeetsConvectionSupport (annularCutoffModes (ratio * heatScale)) D) ∧
        (d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))) ^ 2 / 2 ≤
          ∑ z ∈ P, ‖∫ t in Ioc a q,
            ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
        x.1 = P.image (fun z => if second then z.2.2 else z.2.1) := by
  obtain ⟨v, hheat, Q, hQ, hQmass, second, P, hPQ, hPne, hPmass, x, hx, hcluster, hglobal⟩ := hrecord
  have hadmitted : x ∈ (ret.addSourceEvents parents).admittedHeatEvents := by
    rcases ret.addSourceEvents_admitted_or_below parents hx with hadmitted | ⟨n, hn, hbelow⟩
    · exact hadmitted
    · exact (hbelow.not_ge (hfloor x hx n hn)).elim
  exact ⟨x, Finset.mem_union_right _ hadmitted, hx, hglobal, Q, second, P, hPQ, hPne, hQ, hPmass, hcluster⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
