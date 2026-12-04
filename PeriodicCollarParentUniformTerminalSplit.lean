import PeriodicCollarParentUniformCenteredLift

open scoped SchwartzMap

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5700000 in
/-- The uniform image allowance applies to the specified lift and to
    any finite symmetric physical section containing its detector modes. -/
theorem exists_uniform_centered_terminal_cutoff_or_exterior_of_decay
    {E C kinetic allowance : ℝ} (hC : 0 ≤ C) (hAllowance : 0 < allowance) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ (F : Space ≃L[ℝ] Space),
      ‖F.toContinuousLinearMap‖ ≤ E →
      ∀ (center : Space) (D : Finset WaveVector) (v : WaveVector → ComplexVelocity) (Q : 𝓢(Space, Space)),
      (∀ y, ‖Q y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) →
      let corner : Space := fun i => center i - 1 / 2
      (∀ x ∈ periodicCell corner,
          realFourierPacket D (fun n => conjugateVelocity (v n)) x = ((scale : ℝ) * Real.sqrt (scale : ℝ)) • F
            (∑' n : WaveVector, Q ((scale : ℝ) • F.symm (x + periodicCellIntegerShift n - center)))) →
      ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w → cellEnergy corner w ≤ kinetic →
      ∀ O : Finset WaveVector, (∀ k, -k ∈ O ↔ k ∈ O) → D ⊆ O → ∀ (χ : Space → ℝ), Continuous χ →
      ∀ {frontier : ℝ},
        frontier ≤ |Real.sqrt (scale : ℝ) * (periodicBandPairing D v (velocityFourierCoeff w)).re| →
        let lift (x : Space) := ((scale : ℝ) * Real.sqrt (scale : ℝ)) • F (Q ((scale : ℝ) • F.symm (x - center)))
        let wO := periodicTerminalAnnularVelocity O w
        let read (g : Space → Space) := Real.sqrt (scale : ℝ) * cellIntegral corner (fun x => dotVelocity (g x) (wO x))
        (frontier - allowance) / 2 ≤ |read (fun x => χ x • lift x)| ∨
          (frontier - allowance) / 2 ≤ |read (fun x => (1 - χ x) • lift x)| := by
  let E₁ := max 1 E
  have hE₁ : 0 < E₁ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨K, hK, hImage⟩ := exists_recordedAnnular_centered_periodicImage_error_le
  let U := K * (E₁ * C * (8 * E₁) ^ (6 : ℕ)) * Real.sqrt kinetic
  let Λ := max 1 (U / allowance)
  refine ⟨Λ, le_max_left _ _, ?_⟩
  intro scale hΛ F hF center D v Q hDecay corner hRep w hw hEnergy O hO hDO χ hχ frontier hHit lift wO read
  have hscale₁ := (le_max_left (1 : ℝ) (U / allowance)).trans hΛ
  have hscale := zero_lt_one.trans_le hscale₁
  have hF₁ := hF.trans (le_max_right 1 E)
  have hLiftc : Continuous lift := continuous_const.smul (F.continuous.comp (Q.continuous.comp
    (continuous_const.smul (F.symm.continuous.comp (continuous_id.sub continuous_const)))))
  have hDebit := hImage hscale hE₁ hC F hF₁ Q Q.continuous hDecay center D O v w hRep
  have hSmall : U / (scale : ℝ) ^ (4 : ℕ) ≤ allowance := by
    apply (div_le_iff₀ (pow_pos hscale _)).mpr
    have hh : U ≤ (scale : ℝ) * allowance :=
      (div_le_iff₀ hAllowance).mp ((le_max_right 1 (U / allowance)).trans hΛ)
    have hPow : (scale : ℝ) ≤ (scale : ℝ) ^ (4 : ℕ) := by
      simpa only [pow_one] using pow_le_pow_right₀ hscale₁ (show (1 : ℕ) ≤ 4 by decide)
    exact hh.trans ((mul_comm (scale : ℝ) allowance).le.trans
      (mul_le_mul_of_nonneg_left hPow hAllowance.le))
  refine recordedAnnular_terminal_cutoff_or_exterior_of_error hw corner D O hO hDO v (scale : ℝ) lift hLiftc χ hχ hHit ?_
  exact (hDebit.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((cellEnergy_periodicTerminalAnnularVelocity_le hw corner O hO).trans hEnergy))
      (by positivity))).trans ((by dsimp only [U]; ring : _ = U / (scale : ℝ) ^ (4 : ℕ)).trans_le hSmall)

#print axioms exists_uniform_centered_terminal_cutoff_or_exterior_of_decay

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5700000 in
/-- Above a fixed scale threshold, the exact centered Schwartz lift of
    the selected collar spends at most the stated terminal allowance on
    periodic images. The surviving reading is the chart interior or the
    exact annular exterior detector on the same physical cell. -/
theorem exists_uniform_centered_collared_terminal_cutoff_or_exterior
    {lo hi L E M kinetic allowance : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hM : 0 ≤ M) (hKinetic : 0 ≤ kinetic) (hAllowance : 0 < allowance) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ (F : Space ≃L[ℝ] Space),
      LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
      ∀ (center : Space),
      (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ L) →
      ∀ (a : OwnershipInputPacketIndex → ℂ) (s : ℂ),
      (scale : ℝ) * Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖s * a (Sum.inr z, j)‖ ^ 2) ≤ M →
      let J := periodicConvectionGridOwnershipInputs H
      let D := ownershipInputClusterModes J
      let v (n : WaveVector) := s • ownershipClusterVelocityTest J a n
      let corner : Space := fun i => center i - 1 / 2
      ∃ Q : 𝓢(Space, Space), ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w → cellEnergy corner w ≤ kinetic →
        ∀ O : Finset WaveVector, (∀ k, -k ∈ O ↔ k ∈ O) → D ⊆ O → ∀ (χ : Space → ℝ), Continuous χ → ∀ {frontier : ℝ},
        frontier ≤ |Real.sqrt (scale : ℝ) * (periodicBandPairing D v (velocityFourierCoeff w)).re| →
        let lift (x : Space) := ((scale : ℝ) * Real.sqrt (scale : ℝ)) • F (Q ((scale : ℝ) • F.symm (x - center)))
        let wO := periodicTerminalAnnularVelocity O w
        let read (g : Space → Space) := Real.sqrt (scale : ℝ) * cellIntegral corner (fun x => dotVelocity (g x) (wO x))
        (frontier - allowance) / 2 ≤ |read (fun x => χ x • lift x)| ∨
          (frontier - allowance) / 2 ≤ |read (fun x => (1 - χ x) • lift x)| := by
  obtain ⟨C, hC, hLift⟩ := exists_uniform_centered_affine_lift_ownershipClusterVelocityTest_grid hlo hhi hL hE hM
  obtain ⟨Λ, hΛ, hSplit⟩ := exists_uniform_centered_terminal_cutoff_or_exterior_of_decay (E := E)
    (kinetic := kinetic) hC hAllowance
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hLarge F hdet hF hFs H hH center hCenter a s hCap J D v corner
  obtain ⟨Q, hDecay, hRep⟩ := hLift scale (zero_lt_one.trans_le (hΛ.trans hLarge))
    F hdet hF hFs H hH center hCenter a s hCap
  exact ⟨Q, hSplit scale hLarge F hF center D v Q hDecay hRep⟩

#print axioms exists_uniform_centered_collared_terminal_cutoff_or_exterior

end NavierStokes
