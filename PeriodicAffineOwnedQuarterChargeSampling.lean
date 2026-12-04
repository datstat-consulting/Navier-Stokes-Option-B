import PeriodicAffineOwnedQuarterChargeParent

namespace NavierStokes

/-- The owned sampler's section and strict shell bounds give the paired
    padding and relative shell bounds of the quarter-charge parent theorem. -/
theorem ownedSmoothDyadicGate_sampling_quarter_parent_inputs
    {scale ρ A : ℝ} {E : Finset WaveVector} (Jinput Jhigh : Finset ℤ) :
    let J : Fin 3 → Finset ℤ := ![Jinput, Jinput, Jhigh]
    let p := periodicSmoothConvectionMultipliers J
    (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
    (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
      (ρ * scale) / 16 < periodicDyadicScale k ∧ periodicDyadicScale k < 32 * (A * scale)) →
    (∀ n ∉ E, periodicDyadicOutputMultiplier Jinput n = 0 ∧ periodicDyadicOutputMultiplier Jhigh n = 0) ∧
    (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
      (ρ / 16) * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ (32 * A) * scale) := by
  intro J p hPad hShell
  refine ⟨fun n hn => ⟨hPad 0 n hn, hPad 2 n hn⟩, ?_⟩
  intro k hk
  rw [show (ρ / 16) * scale = (ρ * scale) / 16 by ring,
    show (32 * A) * scale = 32 * (A * scale) by ring]
  exact ⟨(hShell k hk).1.le, (hShell k hk).2.le⟩

end NavierStokes
