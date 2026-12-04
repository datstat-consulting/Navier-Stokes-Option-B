import PeriodicTaylorReceiverCoefficientBound

open MeasureTheory Set

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

set_option maxHeartbeats 2500000 in
/-- A uniform bound for each low-band input coefficient gives a receiver
    coefficient bound independent of the retained section and mask. -/
theorem exists_periodicFloorLowLowReceiver_uniform_coeff_bound (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (M : ℝ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ l ∈ S, l ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity) (V D : ℝ), 0 ≤ V → 0 ≤ D →
      (∀ j, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁
        (fun k => if k ∈ retainedRegistryInputModes N E then c k else 0) j‖ ≤ V) →
      (∀ n i, ‖c n i‖ ≤ D) → ∀ (n : WaveVector) (i : Fin 3),
      ‖periodicFloorLowLowReceiverCoeff M S N E hE₀ a ha ha₁ w c n i‖ ≤
        (C * V) * ((annularCutoffModes M).card * 3 * D) := by
  classical
  obtain ⟨C, hC, hcoeff⟩ := exists_periodicFloorLowLowReceiver_coeff_bound N
  refine ⟨C, hC, ?_⟩
  intro M K S E hE₀ hK hS a ha ha₁ haK w hw c V D hV hD hv hc n i
  let low := (retainedRegistryInputModes N E).filter (fun k => frequencyMagnitude k ≤ M)
  let modes := annularCutoffModes M
  let Q := low.product (Finset.univ : Finset (Fin 3))
  let P := modes.product (Finset.univ : Finset (Fin 3))
  have hlow : low ⊆ modes := by
    intro k hk
    obtain ⟨hkD, hkM⟩ := Finset.mem_filter.mp hk
    have hkE : k ∈ E := Finset.filter_subset _ _ hkD
    exact mem_annularCutoffModes.mpr ⟨fun hz => hE₀ (hz ▸ hkE), hkM⟩
  have hQP : Q ⊆ P := Finset.product_subset_product hlow Subset.rfl
  have hsum : (∑ z ∈ Q, ‖c z.1 z.2‖) ≤ (modes.card : ℝ) * 3 * D := by
    calc
      _ ≤ ∑ z ∈ P, ‖c z.1 z.2‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hQP (fun z _ _ => norm_nonneg _)
      _ ≤ ∑ _z ∈ P, D := Finset.sum_le_sum fun z _ => hc z.1 z.2
      _ = _ := by
        dsimp only [P]
        simp [Finset.card_product, nsmul_eq_mul]
  exact (hcoeff M K S E hE₀ hK hS a ha ha₁ haK w hw c V hV hv n i).trans
    (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hV))

end NavierStokes
