import PeriodicTaylorReceiverUniformBound

open MeasureTheory Set

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

set_option maxHeartbeats 2500000 in
/-- Initial energy bounds every retained Taylor-receiver coefficient,
    uniformly over the section, mask, selector, and regular time. -/
theorem SolvesOn.exists_uniform_taylorReceiver_coeff_of_energy
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (M : ℝ) (N : ℕ) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ l ∈ S, l ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (n : WaveVector) (i : Fin 3),
      ‖periodicFloorLowLowReceiverCoeff M S N E hE₀ a ha ha₁ w
        (velocityFourierCoeff (fun x => u (x, t))) n i‖ ≤ D := by
  obtain ⟨C, hC, hcoeff⟩ := exists_periodicFloorLowLowReceiver_uniform_coeff_bound N
  obtain ⟨C₁, hC₁, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let energy := cellEnergy 0 u₀
  let V := C₁ * Real.sqrt energy
  let W := 1 + energy
  let D := 1 + (C * V) * ((annularCutoffModes M).card * 3 * W)
  have henergy : 0 ≤ energy := cellEnergy_nonneg 0 u₀
  have hV : 0 ≤ V := mul_nonneg hC₁ (Real.sqrt_nonneg _)
  have hW : 0 ≤ W := by dsimp only [W]; linarith
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro t ht K S E hE₀ hK hS a ha ha₁ haK w hw n i
  let c := velocityFourierCoeff (fun x => u (x, t))
  let Q := retainedRegistryInputModes N E
  let f (k : WaveVector) := if k ∈ Q then c k else 0
  have hQE : Q ⊆ E := Finset.filter_subset _ _
  have hv (j : Fin 3) : ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ f j‖ ≤ V :=
    hloc K E hE₀ hK a ha ha₁ haK f _ (Real.sqrt_nonneg _)
      (fun j => hu.norm_cutSolenoidalSection_le_initial hν ht Q E hE₀ hQE j) j
  have hc (k : WaveVector) (j : Fin 3) : ‖c k j‖ ≤ W := by
    have huS := hu.smoothPeriodicSolenoidal_slice ht
    have hE := cellEnergy_le_initial hu hν ht 0
    exact (norm_le_pi_norm (c k) j).trans
      ((norm_velocityFourierCoeff_le_energy huS.1.continuous huS.2.1 k).trans (add_le_add le_rfl hE))
  have h := hcoeff M K S E hE₀ hK hS a ha ha₁ haK w hw c V W hV hW hv hc n i
  exact h.trans (le_add_of_nonneg_left zero_le_one)

end NavierStokes
