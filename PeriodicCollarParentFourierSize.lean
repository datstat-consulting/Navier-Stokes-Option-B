import PeriodicCollarParentSchwartzLift
import PeriodicCollarParentFourierModulationRow
import PeriodicCollarParentClusterDecay

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4700000 in
/-- The exact collar Fourier profile has a uniform pointwise size bound
    after the spatial scale is factored out. This sums the actual sampled
    modulations with their physical Gaussian normalization. -/
theorem norm_periodicCollarParentContinuumFourierProfile_le {lo hi L : ℝ}
    (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * scale) →
      ∀ (center : PacketTorus), (∀ z ∈ H, scale * ‖periodicPacketGridPoint z.2.1 - center‖ ≤ L) →
      ∀ (a : OwnershipInputPacketIndex → ℂ) (anchor : GridPhase → Space) (i : Fin 3) (ξ : V),
      ‖periodicCollarParentContinuumFourierProfile H a anchor i ξ‖ ≤
        (C / Real.sqrt scale) * Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2) := by
  classical
  obtain ⟨A, hA, hAtom⟩ := norm_periodicTerminalAtomContinuumFourierProfile_le_modulation 4
  obtain ⟨G, hG, hRow⟩ := periodicConvectionCollar_modulation_weighted_sum_le
  obtain ⟨N, hN⟩ := exists_card_bound_periodicDyadicScales_in_relative_window (hi := hi) hlo
  let C := A * (G * (1 + hi * L) ^ (4 : ℕ)) / Real.sqrt lo
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C * Real.sqrt N, by positivity, ?_⟩
  intro scale hscale H hH center hCenter a anchor i ξ
  let S := H.image Sigma.fst
  let P (k : ℤ) := periodicDiscreteConvectionShellLabels H k
  let Pow (k : ℤ) := ∑ z ∈ P k, ∑ j : Fin 3, ‖a (Sum.inr (⟨k, z⟩ : GridPhase), j)‖ ^ 2
  have hPow (k : ℤ) : 0 ≤ Pow k := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hPower : (∑ k ∈ S, Pow k) = ∑ z ∈ H, ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2 :=
    (sum_periodicDiscreteConvection_by_shell H (fun z => ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2)).symm
  have hCount : S.card ≤ N := hN hscale S (fun _ hk => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    exact (hH z hz).2)
  -- The shell dilation is only used inside each atom; its norm bound is
  -- uniform over its argument.
  unfold periodicCollarParentContinuumFourierProfile
  rw [sum_periodicDiscreteConvection_by_shell H]
  let atom (z : GridPhase) (j : Fin 3) := periodicTerminalAtomContinuumFourierProfile z (anchor z) i j
    (terminalAtomFrequencyDilation z ξ)
  change ‖∑ k ∈ S, ∑ z ∈ P k, ∑ j : Fin 3, a (Sum.inr (⟨k, z⟩ : GridPhase), j) * atom ⟨k, z⟩ j‖ ≤ _
  have hPerShell (k : ℤ) (hk : k ∈ S) :
      ‖∑ z ∈ P k, ∑ j : Fin 3, a (Sum.inr (⟨k, z⟩ : GridPhase), j) * atom ⟨k, z⟩ j‖ ≤
        (C / Real.sqrt scale) * Real.sqrt (Pow k) := by
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hk
    let R := periodicDyadicScale z₀.1
    let σ := periodicConvectionGridAmplitude z₀.1
    let f (z : PeriodicConvectionGridPacket z₀.1) := σ / (1 + frequencyMagnitude z.2 / R) ^ (4 : ℕ)
    have hR : 0 < R := periodicDyadicScale_pos _
    have h := hH z₀ hz₀
    have hLocal (z : PeriodicConvectionGridPacket z₀.1) (hz : z ∈ P z₀.1) :
        R * ‖periodicPacketGridPoint z.1 - center‖ ≤ hi * L := by
      have h₁ := mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg (periodicPacketGridPoint z.1 - center))
      have h₂ := hCenter _ ((mem_periodicDiscreteConvectionShellLabels H _ _).mp hz)
      exact h₁.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ hhi.le)
    have hCap := hRow h.1 center (P z₀.1) (mul_nonneg hhi.le hL) hLocal
      (fun z j => a (Sum.inr (⟨z₀.1, z⟩ : GridPhase), j))
    have hF : 0 ≤ A / Real.sqrt R := by positivity
    have hF' (z : PeriodicConvectionGridPacket z₀.1) (j : Fin 3) :
        ‖atom ⟨z₀.1, z⟩ j‖ ≤ (A / Real.sqrt R) * f z := by
      refine (hAtom ⟨z₀.1, z⟩ (anchor ⟨z₀.1, z⟩) i j _).trans_eq ?_
      change A * σ / (Real.sqrt R * (1 + frequencyMagnitude z.2 / R) ^ (4 : ℕ)) =
        (A / Real.sqrt R) * (σ / (1 + frequencyMagnitude z.2 / R) ^ (4 : ℕ))
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    calc
      _ ≤ ∑ z ∈ P z₀.1, ∑ j : Fin 3, ‖a (Sum.inr (⟨z₀.1, z⟩ : GridPhase), j)‖ * ((A / Real.sqrt R) * f z) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_sum_le _ _).trans ?_)
        exact Finset.sum_le_sum fun j _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hF' z j) (norm_nonneg _)
      _ = (A / Real.sqrt R) * ∑ z ∈ P z₀.1, ∑ j : Fin 3, ‖a (Sum.inr (⟨z₀.1, z⟩ : GridPhase), j)‖ * f z := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (A / Real.sqrt R) * (G * (1 + hi * L) ^ (4 : ℕ) * Real.sqrt (Pow z₀.1)) :=
        mul_le_mul_of_nonneg_left hCap hF
      _ ≤ (A / (Real.sqrt lo * Real.sqrt scale)) * (G * (1 + hi * L) ^ (4 : ℕ) * Real.sqrt (Pow z₀.1)) := by
        have hcomp := Real.sqrt_le_sqrt h.2.1
        rw [Real.sqrt_mul hlo.le] at hcomp
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hA (by positivity) hcomp) (by positivity)
      _ = _ := by dsimp only [C]; ring
  calc
    _ ≤ ∑ k ∈ S, (C / Real.sqrt scale) * Real.sqrt (Pow k) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hPerShell k hk)
    _ = (C / Real.sqrt scale) * ∑ k ∈ S, (1 : ℝ) * Real.sqrt (Pow k) := by simp only [Finset.mul_sum, one_mul]
    _ ≤ (C / Real.sqrt scale) * (Real.sqrt N * Real.sqrt (∑ k ∈ S, Pow k)) := by
      have hh := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun k => Real.sqrt (Pow k))
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Real.sq_sqrt (hPow _)] at hh
      exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast hCount)) (Real.sqrt_nonneg _))) (by positivity)
    _ = _ := by rw [hPower]; ring

#print axioms norm_periodicCollarParentContinuumFourierProfile_le

end NavierStokes
