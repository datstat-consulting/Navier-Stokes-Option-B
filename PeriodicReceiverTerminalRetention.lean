import PeriodicFlexibleReceiverFloorSaturation

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxHeartbeats 3000000 in
/-- One amplitude retains the terminal detector for every active subset of
    an expanded receiver hull and every padded signed section. -/
theorem exists_receiverCell_terminal_retention (ret : RegeneratedRetest regs basePoint)
    (extra : Register) (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n) :
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ hA : 0 ≤ A, ∀ active ⊆ ret.events ∪ extra,
      ∀ (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) (i : CellLabel),
        terminal / 4 ≤ scale * (ret.receiverCellTestAt N extra active A hA S hS i).maskEnergy u s := by
  classical
  obtain ⟨A₀, hA₀, hkeep⟩ := ret.exists_receiverHull_retention ∅ ∅ ∅ (by simp) hr hs
    (terminal := terminal) (deficit := 1) hterminal (by norm_num) hseed extra
  refine ⟨A₀, hA₀, ?_⟩
  intro A hAA hA active hactive N S hS i
  have hactive' : active ⊆ ret.events ∪ (ret.admittedReceiverEvents ∅ ∅ ∅ ∪ extra) := by
    simpa [admittedReceiverEvents] using hactive
  have hretain := hkeep A hAA active hactive'
  rcases hretain with ⟨ha, ha₁, _, hterminalMask⟩
  simp only [admittedReceiverEvents, Finset.filter_empty, Finset.empty_union] at hterminalMask
  let test := ret.receiverCellTestAt N extra active A hA S hS i
  have hpad : test.maskEnergy u s =
      ∑ j : Fin 3, (⟪periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
        (periodicModeSynthesis ret.sectionModes (fun n => velocityFourierCoeff (fun x => u (x, s)) n j)),
        periodicModeSynthesis ret.sectionModes (fun n => velocityFourierCoeff (fun x => u (x, s)) n j)⟫_ℂ).re := by
    unfold PeriodicRetainedTransitionTest.maskEnergy
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg Complex.re (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding ret.shells
      ret.sectionModes (ret.receiverSignedSection N) Finset.subset_union_left
      ret.zero_notMem_sectionModes (ret.zero_notMem_receiverSignedSection N) ret.band_subset_sectionModes
      test.mask test.maskMeasurable test.maskBound test.maskSupported _).symm
  rw [hpad]
  exact hterminalMask

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
