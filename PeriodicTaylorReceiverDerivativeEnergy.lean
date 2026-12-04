import PeriodicFourierPacketDerivativeBound
import PeriodicTaylorReceiverEnergyBound

open MeasureTheory Set

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

set_option maxHeartbeats 2500000 in
/-- Initial energy bounds the spatial derivative of the Taylor receiver,
    uniformly over regular time, retained section, mask, and selector. -/
theorem SolvesOn.exists_uniform_taylorReceiver_derivative_of_energy
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (M : ℝ) (N : ℕ) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ l ∈ S, l ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ x : Space, ‖fderiv ℝ (periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w
        (velocityFourierCoeff (fun y => u (y, t)))) x‖ ≤ D := by
  obtain ⟨B, hB, hcoeff⟩ := hu.exists_uniform_taylorReceiver_coeff_of_energy hν M N
  let modes := annularCutoffModes M
  let D := 1 + B * ∑ n ∈ modes, ‖modePhase (-n)‖
  have hsum : 0 ≤ ∑ n ∈ modes, ‖modePhase (-n)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro t ht K S E hE₀ hK hS a ha ha₁ haK w hw x
  let low := (retainedRegistryInputModes N E).filter (fun k => frequencyMagnitude k ≤ M)
  have hlow : low ⊆ modes := by
    intro n hn
    obtain ⟨hnD, hnM⟩ := Finset.mem_filter.mp hn
    have hnE : n ∈ E := Finset.filter_subset _ _ hnD
    exact mem_annularCutoffModes.mpr ⟨fun hz => hE₀ (hz ▸ hnE), hnM⟩
  rw [periodicFloorLowLowReceiver_eq_coeff_packet]
  have h := norm_fderiv_realFourierPacket_le_of_coeff_bound low
    (periodicFloorLowLowReceiverCoeff M S N E hE₀ a ha ha₁ w (velocityFourierCoeff (fun y => u (y, t)))) hB.le
    (fun n _ i => hcoeff t ht K S E hE₀ hK hS a ha ha₁ haK w hw n i) x
  refine h.trans ?_
  apply (mul_le_mul_of_nonneg_left ?_ hB.le).trans (le_add_of_nonneg_left zero_le_one)
  exact Finset.sum_le_sum_of_subset_of_nonneg hlow (fun n _ _ => norm_nonneg _)

end NavierStokes
