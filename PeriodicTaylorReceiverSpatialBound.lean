import PeriodicTaylorReceiverPointwise
import PeriodicTaylorReceiverEnergyBound

open MeasureTheory Set

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

set_option maxHeartbeats 2200000 in
/-- Initial energy bounds the physical Taylor receiver pointwise,
    uniformly over regular time and every admissible hull selector. -/
theorem SolvesOn.exists_uniform_taylorReceiver_pointwise_of_energy
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (M : ℝ) (N : ℕ) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ l ∈ S, l ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ x : Space, ‖periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w
        (velocityFourierCoeff (fun y => u (y, t))) x‖ ≤ D := by
  obtain ⟨B, hB, hcoeff⟩ := hu.exists_uniform_taylorReceiver_coeff_of_energy hν M N
  let D := 1 + ((annularCutoffModes M).card : ℝ) * B
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro t ht K S E hE₀ hK hS a ha ha₁ haK w hw x
  have h := norm_periodicFloorLowLowReceiver_le_of_coeff_bound M S N E hE₀ a ha ha₁ w
    (velocityFourierCoeff (fun y => u (y, t))) hB.le
    (hcoeff t ht K S E hE₀ hK hS a ha ha₁ haK w hw) x
  exact h.trans (le_add_of_nonneg_left zero_le_one)

end NavierStokes
