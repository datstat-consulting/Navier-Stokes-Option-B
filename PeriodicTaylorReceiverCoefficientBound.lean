import PeriodicDynamicAffineLateBoundParents

open MeasureTheory Set

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- Fourier coefficient of the retained two-low physical receiver. -/
noncomputable def periodicFloorLowLowReceiverCoeff
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity)
    (n : WaveVector) (i : Fin 3) : ℂ :=
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun k => frequencyMagnitude k ≤ M)
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (fun k => if k ∈ D then c k else 0)
  let F := periodicSolenoidalSectionLinear E hE₀
  ∑ z ∈ low.product (Finset.univ : Finset (Fin 3)), c z.1 z.2 * periodicSectionSourceKernel S F F v w ((n, i), z)

/-- The retained receiver is the finite Fourier synthesis of those coefficients. -/
theorem periodicFloorLowLowReceiver_eq_coeff_packet
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) :
    periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w c =
      realFourierPacket ((retainedRegistryInputModes N E).filter (fun k => frequencyMagnitude k ≤ M))
        (periodicFloorLowLowReceiverCoeff M S N E hE₀ a ha ha₁ w c) := rfl

set_option maxHeartbeats 2200000 in
/-- A bounded selector and mask give a coefficient bound independent
    of the particular receiver hull. -/
theorem exists_periodicFloorLowLowReceiver_coeff_bound (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (M : ℝ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ l ∈ S, l ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity) (V : ℝ), 0 ≤ V →
      (∀ j, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁
        (fun k => if k ∈ retainedRegistryInputModes N E then c k else 0) j‖ ≤ V) →
      ∀ (n : WaveVector) (i : Fin 3),
      ‖periodicFloorLowLowReceiverCoeff M S N E hE₀ a ha ha₁ w c n i‖ ≤
        (C * V) * ∑ z ∈ ((retainedRegistryInputModes N E).filter (fun k => frequencyMagnitude k ≤ M)).product
          (Finset.univ : Finset (Fin 3)), ‖c z.1 z.2‖ := by
  classical
  obtain ⟨C, hC, hkernel⟩ := exists_norm_periodicSectionSourceKernel_le_of_residual N
  refine ⟨C, hC, ?_⟩
  intro M K S E hE₀ hK hS a ha ha₁ haK w hw c V hV hv n i
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun k => frequencyMagnitude k ≤ M)
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (fun k => if k ∈ D then c k else 0)
  let F := periodicSolenoidalSectionLinear E hE₀
  have hker (z : PeriodicSourceIndex) : ‖periodicSectionSourceKernel S F F v w z‖ ≤ C * V := by
    simpa only [Bool.false_eq_true, ↓reduceIte, F, v, D] using
      hkernel K S E hE₀ hK hS a ha ha₁ haK v w hw V hV hv false false z
  change ‖∑ z ∈ low.product (Finset.univ : Finset (Fin 3)), c z.1 z.2 *
    periodicSectionSourceKernel S F F v w ((n, i), z)‖ ≤ _
  calc
    _ ≤ ∑ z ∈ low.product (Finset.univ : Finset (Fin 3)),
        ‖c z.1 z.2‖ * ‖periodicSectionSourceKernel S F F v w ((n, i), z)‖ := by
      simpa only [norm_mul] using norm_sum_le (s := low.product (Finset.univ : Finset (Fin 3)))
        (fun z : WaveVector × Fin 3 => c z.1 z.2 * periodicSectionSourceKernel S F F v w ((n, i), z))
    _ ≤ ∑ z ∈ low.product (Finset.univ : Finset (Fin 3)), ‖c z.1 z.2‖ * (C * V) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hker ((n, i), z)) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring

end NavierStokes
