import PeriodicCollarParentPacketDecay
import PeriodicDiscreteConvectionShellSets

open scoped ENNReal

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
/-- The physical synthesis on one sampled input shell decays away from
    the selected spatial centers, with the square sum of their actual
    polarized coefficients as its prefactor. -/
theorem norm_periodicCollarParent_shellSum_le_of_spatial_separation (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k →
      ∀ (D : Finset WaveVector) (P : Finset (PeriodicConvectionGridPacket k)),
        periodicDyadicBandModes k ⊆ D → ∀ (a : GridPhase → Fin 3 → ℂ) (x : PacketTorus)
        (i : Fin 3) (d : ℝ), 0 ≤ d →
        (∀ z ∈ P, d ≤ periodicDyadicScale k * ‖periodicPacketGridPoint z.1 - x‖) →
        let R := periodicDyadicScale k
        ‖∑ z ∈ P, ∑ j : Fin 3, a ⟨k, z⟩ j * periodicComplexVelocityModeSum D
          (fun n => (frequencyMagnitude n : ℂ) •
            periodicDiscreteSolenoidalPacketModes ⟨k, z⟩ (Pi.single j (1 : ℂ)) n) x i‖ ≤
          C * (R * (R * Real.sqrt R)) *
            Real.sqrt (∑ z ∈ P, ∑ j : Fin 3, ‖a ⟨k, z⟩ j‖ ^ 2) / (1 + d) ^ m := by
  classical
  obtain ⟨A, hA, hGrid⟩ := periodicConvectionGridWeight_sum_inversePow_le
  obtain ⟨B, hB, hAtom⟩ := norm_periodicComplexVelocityModeSum_discreteGradient_le_phase (m + 4)
  refine ⟨B * Real.sqrt (3 * A), by positivity, ?_⟩
  intro k hk D P hD a x i d hd hsep R
  let σ := periodicConvectionGridAmplitude k
  let W (z : PeriodicConvectionGridPacket k) :=
    periodicPacketMixedDistance R R (x, 0) (periodicConvectionGridPacketPoint k z)
  let F (z : PeriodicConvectionGridPacket k) := 1 / (1 + W z) ^ (4 : ℕ)
  let atom (z : PeriodicConvectionGridPacket k) (j : Fin 3) :=
    periodicComplexVelocityModeSum D (fun n => (frequencyMagnitude n : ℂ) •
      periodicDiscreteSolenoidalPacketModes ⟨k, z⟩ (Pi.single j (1 : ℂ)) n) x i
  have hR : 0 < R := periodicDyadicScale_pos k
  have hR₁ : 1 ≤ R := by simpa only [R, periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  have hσ : 0 ≤ σ := periodicConvectionGridAmplitude_nonneg k
  have hW₀ (z : PeriodicConvectionGridPacket k) : 0 ≤ W z :=
    periodicPacketMixedDistance_nonneg hR.le hR.le _ _
  have hW (z : PeriodicConvectionGridPacket k) :
      W z = R * ‖periodicPacketGridPoint z.1 - x‖ + frequencyMagnitude z.2 / R := by
    simp only [W, periodicPacketMixedDistance, periodicConvectionGridPacketPoint, periodicConvectionGridPhase,
      norm_sub_rev x, zero_sub, frequencyMagnitude_neg]
  have hrow : σ ^ 2 * (∑ z ∈ P, F z ^ 2) ≤ A := by
    have hh := hGrid k hk hR (le_refl R) hR₁ (x, 0) P
    have hnonneg (z : PeriodicConvectionGridPacket k) :
        0 ≤ 1 / (1 + W z) ^ (8 : ℕ) := by positivity [hW₀ z]
    change ENNReal.ofReal (σ ^ 2) * (∑ z ∈ P, ENNReal.ofReal (1 / (1 + W z) ^ (8 : ℕ))) ≤
      ENNReal.ofReal (A * (R / R) ^ 3) at hh
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hnonneg z), ← ENNReal.ofReal_mul (sq_nonneg σ),
      div_self hR.ne', one_pow, mul_one] at hh
    have hF (z : PeriodicConvectionGridPacket k) : F z ^ 2 = 1 / (1 + W z) ^ (8 : ℕ) := by
      simp [F, ← pow_mul]
    simp only [hF]
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp hh
  let K := B * (R * (R * Real.sqrt R)) / (1 + d) ^ m
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hDom (z : PeriodicConvectionGridPacket k) (hz : z ∈ P) (j : Fin 3) : ‖atom z j‖ ≤ K * (σ * F z) := by
    have hsep' : d ≤ W z := (hsep z hz).trans (by
      rw [hW]
      exact le_add_of_nonneg_right (div_nonneg (frequencyMagnitude_nonneg z.2) hR.le))
    have hm : 1 + d ≤ 1 + W z := add_le_add_right hsep' 1
    have hPow : (1 + d) ^ m * (1 + W z) ^ (4 : ℕ) ≤ (1 + W z) ^ (m + 4) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) (by positivity [hW₀ z])
    refine (hAtom D ⟨k, z⟩ x hk hD i j).trans ?_
    change σ * (B * (R * (R * Real.sqrt R)) /
      (1 + (R * ‖periodicPacketGridPoint z.1 - x‖ + frequencyMagnitude z.2 / R)) ^ (m + 4)) ≤ _
    rw [← hW]
    dsimp only [K, F]
    calc
      _ ≤ σ * (B * (R * (R * Real.sqrt R)) / ((1 + d) ^ m * (1 + W z) ^ (4 : ℕ))) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity [hW₀ z]) hPow) hσ
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring
  let labels := P ×ˢ (Finset.univ : Finset (Fin 3))
  let aa (z : PeriodicConvectionGridPacket k × Fin 3) := ‖a ⟨k, z.1⟩ z.2‖
  let FF (z : PeriodicConvectionGridPacket k × Fin 3) := σ * F z.1
  have hProd : (∑ z ∈ labels, FF z ^ 2) ≤ 3 * A := by
    calc
      _ = 3 * (σ ^ 2 * ∑ z ∈ P, F z ^ 2) := by
        simp only [labels, FF, Finset.sum_product, mul_pow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrow (by norm_num)
  change ‖∑ z ∈ P, ∑ j : Fin 3, a ⟨k, z⟩ j * atom z j‖ ≤ _
  have hL : (∑ z ∈ labels, a ⟨k, z.1⟩ z.2 * atom z.1 z.2) =
      ∑ z ∈ P, ∑ j : Fin 3, a ⟨k, z⟩ j * atom z j := Finset.sum_product _ _ _
  rw [← hL]
  calc
    _ ≤ ∑ z ∈ labels, aa z * (K * FF z) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hDom z.1 (Finset.mem_product.mp hz).1 z.2) (norm_nonneg _)
    _ = K * ∑ z ∈ labels, aa z * FF z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ K * (Real.sqrt (∑ z ∈ labels, aa z ^ 2) * Real.sqrt (3 * A)) :=
      mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt labels aa FF).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hProd) (Real.sqrt_nonneg _))) hK
    _ = _ := by simp only [labels, aa, K, Finset.sum_product]; ring

#print axioms norm_periodicCollarParent_shellSum_le_of_spatial_separation

end NavierStokes
