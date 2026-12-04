import PeriodicDiscreteWeightedConvectionSupport

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- A padded-section bound on all active lists applies on the shell
    itself by testing the corresponding singleton sampled list. -/
theorem periodicConvectionActiveShell_of_forall_labels (p : WaveVector → ℂ) (P : ℤ → Prop)
    (h : ∀ J : Finset GridPhase, ∀ z ∈ periodicConvectionActiveGridLabels p J, P z.1)
    (k : ℤ) (hk : ∃ n ∈ periodicDyadicBandModes k, p n ≠ 0) : P k := by
  let z : GridPhase := ⟨k, (0, 0)⟩
  have hz : z ∈ periodicConvectionActiveGridLabels p {z} :=
    (mem_periodicConvectionActiveGridLabels p {z} z).mpr ⟨Finset.mem_singleton_self _, hk⟩
  exact h {z} z hz

end NavierStokes
