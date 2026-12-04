import PeriodicFlexibleReceiverFloorSaturation
import PeriodicReceiverSourceExpansion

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
/-- Select the width, section and signed tolerance before the extra event
    universe. Every corresponding receiver mask has the same prefix energy
    cap until one of its signed transition cells crosses that tolerance. -/
theorem exists_flexibleReceiver_prefixEnergy_stage (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N : ℕ, ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ σ > (0 : ℝ),
      ∀ extra : Register,
      let wide := (ret.addSourceEvents extra).widenReceiverTraces L hL
      ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        ∀ active t, t ∈ Icc r s →
          (∀ i ∈ periodicTransitionLabels L N,
            |(wide.receiverSignedStage extra active A hA N (S active) (hS active)).run
              (wide.zero_notMem_receiverSignedSection N) u r L i t| ≤ σ) →
          ∀ i : CellLabel, (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskEnergy u t ≤
            terminal / scale := by
  classical
  letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  let ε := terminal / (64 * scale)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεgap : scale * ε < terminal / 32 := by
    dsimp only [ε]
    rw [show scale * (terminal / (64 * scale)) = terminal / 64 by field_simp [hscale.ne']]
    linarith only [hterminal]
  obtain ⟨L₀, _, Cdiff, _, Cᵢ, _, Cₒ, _, Cₗ, hCₗ, hbudget⟩ :=
    hu.periodicTraceBlock_energy_le_tolerances (ι := WaveVector ⊕ FloorTaylorEvent) hν hu₀ hmean hr hrs.le hs m
  obtain ⟨N, hbudget⟩ := hbudget ε hε
  obtain ⟨L, _, hLmin, hsmall⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy basePoint u₀) (B := 1) (Cdiff := Cdiff) (Cᵢ := Cᵢ)
    (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := 3) (cOut := 1) (absorb := max L₀ ret.width)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg basePoint u₀) zero_le_one hCₗ zero_lt_one hscale hεgap
  have hL := (le_max_right L₀ ret.width).trans hLmin
  obtain ⟨σ, hσ, A, hA, hsmall⟩ := hsmall N
  refine ⟨L, hL, N, A, hA, σ, hσ, ?_⟩
  intro extra wide
  have hstate (active : Register) := hbudget wide.shells wide.sectionModes wide.zero_notMem_sectionModes
    wide.sectionModes_reflect wide.band_subset_sectionModes (wide.receiverHull extra active) wide.receiverTraces
    (wide.receiverHull_trace_nonempty extra active) (wide.receiverSignedCount extra) (wide.receiverSigned_card_le_count extra active)
    A L hA ((le_max_left L₀ ret.width).trans hLmin) basePoint (wide.zero_notMem_receiverSignedSection N)
  choose S hS henergy using hstate
  refine ⟨S, hS, ?_⟩
  intro active t ht hwithin i
  let F (j : Fin 3) (v : ℝ) := periodicModeSynthesis wide.sectionModes
    (fun n => velocityFourierCoeff (fun x => u (x, v)) n j)
  let stage := wide.receiverSignedStage extra active A hA N (S active) (hS active)
  let Q := periodicDyadicAmbientAntiWick stage.mask stage.maskMeasurable stage.maskBound
  let energy (v : ℝ) := ∑ j : Fin 3, (⟪Q (F j v), F j v⟫_ℂ).re
  let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy basePoint u₀ / 2) +
    (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
  let cells := periodicTransitionLabels L N
  have hsmall' : scale * (error + ∑ _ ∈ cells, σ) < terminal / 32 := by
    simpa only [error, cells, mul_one, one_mul] using hsmall A le_rfl
  have hmask z : 0 ≤ stage.mask z :=
    (periodicPairedSoftUnionMask_bounds wide.shells (wide.receiverHull extra active) wide.receiverCollar
      (L := L) hA z).1
  have hreg := hu.smoothPeriodicSolenoidal_slice (show r ∈ Ico 0 T from ⟨hr, hrs.trans hs⟩)
  have her : scale * energy r ≤ terminal / 8 :=
    (mul_le_mul_of_nonneg_left (sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor
      hreg.1.continuous hreg.2.1 _ wide.sectionModes wide.zero_notMem_sectionModes wide.shells
      (fun _ hk => wide.shell_scale_ge hk) stage.mask stage.maskMeasurable hmask stage.maskBound stage.maskSupported)
      hscale.le).trans hreset
  have hcap := ((henergy active (fun _ => σ)).1 t ht hwithin).1
  have ht₀ : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
  have hsol (n : WaveVector) := lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ht₀) n)
  have hproject : (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskEnergy u t ≤
      energy r + 2 * (error + ∑ _ ∈ cells, σ) := by
    simpa only [PeriodicRetainedTransitionTest.maskEnergy, receiverCellTestAt, receiverSignedStage,
      periodicSolenoidalSectionSignal, hsol] using hcap
  apply hproject.trans
  apply (le_div_iff₀ hscale).mpr
  have heq : (energy r + 2 * (error + ∑ _ ∈ cells, σ)) * scale =
      scale * energy r + 2 * (scale * (error + ∑ _ ∈ cells, σ)) := by ring
  rw [heq]
  linarith only [her, hsmall', hterminal]

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
