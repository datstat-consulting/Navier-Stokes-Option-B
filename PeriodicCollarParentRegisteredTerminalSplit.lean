import PeriodicCollarParentUniformTerminalSplit
import PeriodicCollarParentRegistryTerminalFrontier

open Set
open scoped SchwartzMap

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
/-- The fixed normalized terminal alternative for the actual earlier
    registry event. The image payment uses the solution's initial kinetic
    energy and the same first-hit coefficient, with the event unchanged. -/
theorem SolvesOn.exists_collared_registry_terminal_cutoff_or_exterior
    {T ν reset lo hi L E frontier : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hreset : 0 ≤ reset) (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E) (hfrontier : 0 < frontier) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ (F : Space ≃L[ℝ] Space),
      LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
      ∀ (center : Space), (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ L) →
      ∀ {q hit : ℝ}, hit < T →
        AffineStrictParentAtLevel hu reset hit ((scale : ℝ) * frontier) (periodicConvectionGridOwnershipInputs H, q) →
        let J := periodicConvectionGridOwnershipInputs H
        let D := ownershipInputClusterModes J
        let corner : Space := fun i => center i - 1 / 2
        let w (x : Space) := u (x, q)
        ∃ Q : 𝓢(Space, Space), ∀ O : Finset WaveVector, (∀ k, -k ∈ O ↔ k ∈ O) → D ⊆ O →
          ∀ (χ : Space → ℝ), Continuous χ →
          let lift (x : Space) := ((scale : ℝ) * Real.sqrt (scale : ℝ)) • F (Q ((scale : ℝ) • F.symm (x - center)))
          let wO := periodicTerminalAnnularVelocity O w
          let read (g : Space → Space) := Real.sqrt (scale : ℝ) * cellIntegral corner (fun x => dotVelocity (g x) (wO x))
          Real.sqrt frontier / (16 * hi) ≤ |read (fun x => χ x • lift x)| ∨
            Real.sqrt frontier / (16 * hi) ≤ |read (fun x => (1 - χ x) • lift x)| := by
  let d := Real.sqrt frontier / (4 * hi)
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨Λ, hΛ, hSplit⟩ := exists_uniform_centered_collared_terminal_cutoff_or_exterior
    (M := (4 * hi)⁻¹) (kinetic := cellEnergy 0 u₀) (allowance := d / 2)
    hlo hhi hL hE (by positivity) (cellEnergy_nonneg 0 u₀) (half_pos hd)
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hLarge F hdet hF hFs H hH center hCenter q hit hHit hEvent J D corner w
  let R := 4 * (hi * (scale : ℝ))
  let s : ℂ := (↑(R * Real.sqrt ((scale : ℝ) * frontier))⁻¹ : ℂ)
  let a := hu.physicalInputPacketCoefficient q
  have hscale := zero_lt_one.trans_le (hΛ.trans hLarge)
  obtain ⟨hCap, hFront⟩ := hu.collared_registry_terminal_coefficient_cap_and_frontier hreset hHit
    hscale hhi hfrontier H (fun z hz => (hH z hz).2.2) hEvent
  obtain ⟨Q, hAlt⟩ := hSplit scale hLarge F hdet hF hFs H hH center hCenter a s hCap.le
  refine ⟨Q, ?_⟩
  intro O hO hDO χ hχ lift wO read
  have hq : q ∈ Ico 0 T := ⟨hreset.trans hEvent.2.1.1.le, hEvent.2.1.2.trans hHit⟩
  have hEnergy : cellEnergy corner w ≤ cellEnergy 0 u₀ := by
    refine (cellEnergy_le_initial hu hν hq corner).trans_eq ?_
    exact (velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 corner).unique
      (velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 0)
  have hReach : d ≤ |Real.sqrt (scale : ℝ) *
      (periodicBandPairing D (fun n => s • ownershipClusterVelocityTest J a n) (velocityFourierCoeff w)).re| := by
    exact hFront.ge.trans (le_abs_self _)
  have hThreshold : (d - d / 2) / 2 = Real.sqrt frontier / (16 * hi) := by dsimp only [d]; ring
  have hh := hAlt (hu.smoothPeriodicSolenoidal_slice hq) hEnergy O hO hDO χ hχ hReach
  simpa only [hThreshold] using hh

#print axioms SolvesOn.exists_collared_registry_terminal_cutoff_or_exterior

end NavierStokes
