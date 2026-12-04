import PeriodicCollarParentCenteredLift

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
open scoped SchwartzMap

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4400000 in
/-- For the actual sampled collar detector, the normalized terminal
    coefficient gives the cutoff or exterior reading after deducting the
    measured periodic image error on the same physical cell. -/
theorem exists_centered_collared_terminal_cutoff_or_exterior :
    ∃ K ≥ (0 : ℝ), ∀ {scale E : ℝ}, 0 < scale → 0 < E →
      ∀ (F : Space ≃L[ℝ] Space), ‖F.toContinuousLinearMap‖ ≤ E →
      ∀ (center : Space) (H : Finset GridPhase) (a : OwnershipInputPacketIndex → ℂ) (s : ℂ),
      let J := periodicConvectionGridOwnershipInputs H
      let D := ownershipInputClusterModes J
      let v (n : WaveVector) := s • ownershipClusterVelocityTest J a n
      let corner : Space := fun i => center i - 1 / 2
      ∃ Q : 𝓢(Space, Space), ∃ C ≥ (0 : ℝ),
        (∀ y, ‖Q y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) ∧
        ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w → ∀ O : Finset WaveVector,
          (∀ k, -k ∈ O ↔ k ∈ O) → D ⊆ O → ∀ (χ : Space → ℝ), Continuous χ → ∀ {frontier : ℝ},
          frontier ≤ |Real.sqrt scale * (periodicBandPairing D v (velocityFourierCoeff w)).re| →
          let lift (x : Space) := (scale * Real.sqrt scale) • F (Q (scale • F.symm (x - center)))
          let wO := periodicTerminalAnnularVelocity O w
          let read (g : Space → Space) := Real.sqrt scale * cellIntegral corner (fun x => dotVelocity (g x) (wO x))
          let error := (K * (E * C * (8 * E) ^ (6 : ℕ)) / scale ^ (4 : ℕ)) * Real.sqrt (cellEnergy corner w)
          (frontier - error) / 2 ≤ |read (fun x => χ x • lift x)| ∨
            (frontier - error) / 2 ≤ |read (fun x => (1 - χ x) • lift x)| := by
  obtain ⟨K, hK, hImage⟩ := exists_recordedAnnular_centered_periodicImage_error_le
  refine ⟨K, hK, ?_⟩
  intro scale E hscale hE F hF center H a s J D v corner
  obtain ⟨Q, C, hC, hDecay, hRep⟩ := exists_centered_affine_lift_ownershipClusterVelocityTest_grid H a s hscale F center
  refine ⟨Q, C, hC, hDecay, ?_⟩
  intro w hw O hO hDO χ hχ frontier hHit lift wO read error
  have hLift : Continuous lift := continuous_const.smul (F.continuous.comp (Q.continuous.comp
    (continuous_const.smul (F.symm.continuous.comp (continuous_id.sub continuous_const)))))
  have hImg := hImage hscale hE hC F hF Q Q.continuous hDecay center D O v w hRep
  refine recordedAnnular_terminal_cutoff_or_exterior_of_error hw corner D O hO hDO v scale lift hLift χ hχ hHit ?_
  exact hImg.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (cellEnergy_periodicTerminalAnnularVelocity_le hw corner O hO))
    (by positivity))

#print axioms exists_centered_collared_terminal_cutoff_or_exterior

end NavierStokes
