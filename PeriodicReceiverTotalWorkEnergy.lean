import PeriodicReceiverTerminalPaddedDissipation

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
/-- The signed sum on the widened receiver controls the same masked energy
    and dissipation up to a root-normalized total work of `terminal / 64`. -/
theorem exists_amplitudeFlexible_totalWorkDissipation_stage (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N : ℕ, ∃ A₀ ≥ (0 : ℝ),
      ∀ A ≥ A₀, ∀ hA : 0 ≤ A, ∀ extra : Register,
      let wide := (ret.addSourceEvents extra).widenReceiverTraces L hL
      ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        ∀ active t, t ∈ Icc r s →
          scale * (∑ i ∈ periodicTransitionLabels L N,
            |(wide.receiverSignedStage extra active A hA N (S active) (hS active)).run
              (wide.zero_notMem_receiverSignedSection N) u r L i t|) ≤ terminal / 64 →
          ∀ i : CellLabel,
            (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskEnergy u t +
              ν * (wide.receiverCellTestAt N extra active A hA (S active) (hS active) i).maskDissipation u r t ≤
                (3 * terminal / 16) / scale := by
  classical
  letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  let ε := terminal / (128 * scale)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεgap : scale * ε < terminal / 64 := by
    dsimp only [ε]
    rw [show scale * (terminal / (128 * scale)) = terminal / 128 by field_simp [hscale.ne']]
    linarith only [hterminal]
  obtain ⟨L₀, _, Cdiff, _, Cᵢ, _, Cₒ, _, Cₗ, hCₗ, hbudget⟩ :=
    hu.periodicTraceBlock_energy_le_tolerances (ι := WaveVector ⊕ FloorTaylorEvent) hν hu₀ hmean hr hrs.le hs m
  obtain ⟨N, hbudget⟩ := hbudget ε hε
  obtain ⟨L, _, hLmin, hsmall⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy basePoint u₀) (B := 1) (Cdiff := Cdiff) (Cᵢ := Cᵢ)
    (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := 3) (cOut := 1) (absorb := max L₀ ret.width)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg basePoint u₀) zero_le_one hCₗ zero_lt_one hscale hεgap
  have hL := (le_max_right L₀ ret.width).trans hLmin
  obtain ⟨σ, hσ, A₀, hA₀, hsmall⟩ := hsmall N
  refine ⟨L, hL, N, A₀, hA₀, ?_⟩
  intro A hAA₀ hA extra wide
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
  let dissipation (v : ℝ) := ∫ w in r..v, ∑ j : Fin 3, ∑ k : Fin 3,
    (⟪Q (periodicSpectralDerivative wide.sectionModes k (F j w)),
      periodicSpectralDerivative wide.sectionModes k (F j w)⟫_ℂ).re
  let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy basePoint u₀ / 2) +
    (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
  let cells := periodicTransitionLabels L N
  let run := stage.run (wide.zero_notMem_receiverSignedSection N) u r L
  change scale * (∑ i ∈ cells, |run i t|) ≤ terminal / 64 at hwithin
  have herror : scale * error < terminal / 64 := by
    have hsum : 0 ≤ ∑ _ ∈ cells, σ := Finset.sum_nonneg fun _ _ => hσ.le
    have hbound : scale * (error + ∑ _ ∈ cells, σ) < terminal / 64 := by
      simpa only [error, cells, mul_one, one_mul] using hsmall A hAA₀
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsum) hscale.le).trans_lt hbound
  have hmask z : 0 ≤ stage.mask z :=
    (periodicPairedSoftUnionMask_bounds wide.shells (wide.receiverHull extra active) wide.receiverCollar
      (L := L) hA z).1
  have hreg := hu.smoothPeriodicSolenoidal_slice (show r ∈ Ico 0 T from ⟨hr, hrs.trans hs⟩)
  have her : scale * energy r ≤ terminal / 8 :=
    (mul_le_mul_of_nonneg_left (sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor
      hreg.1.continuous hreg.2.1 _ wide.sectionModes wide.zero_notMem_sectionModes wide.shells
      (fun _ hk => wide.shell_scale_ge hk) stage.mask stage.maskMeasurable hmask stage.maskBound stage.maskSupported)
      hscale.le).trans hreset
  let test := wide.receiverCellTestAt N extra active A hA (S active) (hS active) i
  have henergyPad : test.maskEnergy u t = energy t := by
    dsimp only [PeriodicRetainedTransitionTest.maskEnergy, test, receiverCellTestAt, receiverSignedStage, energy, F, Q, stage]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg Complex.re (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding wide.shells
      wide.sectionModes (wide.receiverSignedSection N) Finset.subset_union_left
      wide.zero_notMem_sectionModes (wide.zero_notMem_receiverSignedSection N) wide.band_subset_sectionModes
      _ _ _ (fun _ hk _ => if_neg hk) _).symm
  have hdissPad : test.maskDissipation u r t = dissipation t := by
    dsimp only [PeriodicRetainedTransitionTest.maskDissipation, test, receiverCellTestAt, receiverSignedStage,
      dissipation, F, Q, stage]
    simp only [periodicSpectralDerivative_synthesis]
    apply intervalIntegral.integral_congr
    intro v _
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    exact congrArg Complex.re (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding wide.shells
      wide.sectionModes (wide.receiverSignedSection N) Finset.subset_union_left
      wide.zero_notMem_sectionModes (wide.zero_notMem_receiverSignedSection N) wide.band_subset_sectionModes
      _ _ _ (fun _ hk _ => if_neg hk) _).symm
  have hcap := ((henergy active (fun i => |run i t|)).1 t ht (fun _ _ => le_rfl)).2
  have hproject : test.maskEnergy u t + ν * test.maskDissipation u r t ≤
      energy r + 2 * (error + ∑ i ∈ cells, |run i t|) := by
    rw [henergyPad, hdissPad]
    exact hcap
  apply hproject.trans
  apply (le_div_iff₀ hscale).mpr
  have heq : (energy r + 2 * (error + ∑ i ∈ cells, |run i t|)) * scale =
      scale * energy r + 2 * (scale * error + scale * ∑ i ∈ cells, |run i t|) := by ring
  rw [heq]
  linarith only [her, herror, hwithin, hterminal]

#print axioms exists_amplitudeFlexible_totalWorkDissipation_stage

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
