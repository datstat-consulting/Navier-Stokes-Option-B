import PeriodicFlexibleReceiverEnergy
import PeriodicReceiverSectionPadding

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

set_option maxHeartbeats 5000000 in
/-- The prefix energy stage survives padding to any larger Fourier section.
    Its original signed cells are tested in the padded section itself. -/
theorem exists_paddedReceiver_prefixEnergy_stage (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ : ℕ, ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ σ > (0 : ℝ),
      ∀ (N : ℕ), N₀ ≤ N → ∀ extra : Register,
      let wide := (ret.addSourceEvents extra).widenReceiverTraces L hL
      ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        ∀ active t, t ∈ Icc r s →
          (∀ i ∈ periodicTransitionLabels L N₀,
            |(wide.receiverSignedStage extra active A hA N (S active) (hS active)).run
              (wide.zero_notMem_receiverSignedSection N) u r L i t| ≤ σ) →
          ∀ i : CellLabel, (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskEnergy u t ≤
            terminal / scale := by
  classical
  obtain ⟨L, hL, N₀, A, hA, σ, hσ, hstage⟩ :=
    ret.exists_flexibleReceiver_prefixEnergy_stage hν hu₀ hmean hr hs hterminal hreset m hm
  refine ⟨L, hL, N₀, A, hA, σ, hσ, ?_⟩
  intro N hN extra wide
  obtain ⟨S, hS, hcap⟩ := hstage extra
  have hS' (active : Register) : S active ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.mpr ((Finset.mem_range.mp (hS active hk)).trans_le hN)
  refine ⟨S, hS', ?_⟩
  intro active t ht hwithin i
  have hwithin₀ : ∀ j ∈ periodicTransitionLabels L N₀,
      |(wide.receiverSignedStage extra active A hA N₀ (S active) (hS active)).run
        (wide.zero_notMem_receiverSignedSection N₀) u r L j t| ≤ σ := by
    intro j hj
    calc
      _ = |(wide.receiverCellTestAt N₀ extra active A hA (S active) (hS active) j).runningWork u r t| :=
        congrArg abs (wide.receiverCellTestAt_runningWork N₀ extra active A hA (S active) (hS active) j t).symm
      _ = |(wide.receiverCellTestAt N extra active A hA (S active) (hS' active) j).runningWork u r t| :=
        congrArg abs (wide.receiverCellTestAt_runningWork_pad hN extra active A hA (S active) (hS active) (hS' active) j t).symm
      _ = |(wide.receiverSignedStage extra active A hA N (S active) (hS' active)).run
          (wide.zero_notMem_receiverSignedSection N) u r L j t| :=
        congrArg abs (wide.receiverCellTestAt_runningWork N extra active A hA (S active) (hS' active) j t)
      _ ≤ σ := hwithin j hj
  have henergy₀ := hcap active t ht hwithin₀ i
  exact (wide.receiverCellTestAt_maskEnergy_pad hN extra active A hA (S active) (hS active) (hS' active) i t).le.trans henergy₀

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
