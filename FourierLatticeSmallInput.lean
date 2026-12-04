import FourierLattice

open Filter Set

namespace NavierStokes

set_option maxHeartbeats 4800000 in
/-- Restricting either input to radius `M` bounds the convolution of the
    inverse squared frequencies by `80 * M / |k|²` at nonzero output. -/
theorem sum_inv_frequency_sq_convolution_le_of_small_input
    (S : Finset WaveVector) {k : WaveVector} (hk : k ≠ 0) {M : ℝ} (hM : 1 ≤ M)
    (hS : ∀ m ∈ S, min (frequencyMagnitude m) (frequencyMagnitude (k - m)) ≤ M) :
    (∑ m ∈ S, (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹) ≤
      80 * M / frequencyMagnitude k ^ 2 := by
  classical
  have hω : 0 < frequencyMagnitude k :=
    mul_pos (by positivity : 0 < 2 * Real.pi) (Real.sqrt_pos.mpr (waveLengthSq_pos hk))
  by_cases hnear : frequencyMagnitude k ≤ 2 * M
  · refine (sum_inv_frequency_sq_convolution_le S hk).trans ?_
    apply (le_div_iff₀ (sq_pos_of_pos hω)).mpr
    calc
      _ = 40 * frequencyMagnitude k := by field_simp [hω.ne']
      _ ≤ _ := by linarith only [hnear]
  · have hfar : 2 * M < frequencyMagnitude k := lt_of_not_ge hnear
    let weight (m : WaveVector) := (frequencyMagnitude m ^ 2)⁻¹
    have hsmall (D : Finset WaveVector) (hD : ∀ m ∈ D, frequencyMagnitude m ≤ M) :
        (∑ m ∈ D, weight m * weight (k - m)) ≤ 8 * M / frequencyMagnitude k ^ 2 := by
      have hother (m : WaveVector) (hm : m ∈ D) : (frequencyMagnitude k) / 2 ≤ frequencyMagnitude (k - m) := by
        have htriangle := frequencyMagnitude_add_le m (k - m)
        rw [show m + (k - m) = k by abel] at htriangle
        linarith only [htriangle, hD m hm, hfar]
      have hpoint (m : WaveVector) (hm : m ∈ D) :
          weight (k - m) ≤ ((frequencyMagnitude k / 2) ^ 2)⁻¹ := by
        exact (inv_le_inv₀ (sq_pos_of_pos ((half_pos hω).trans_le (hother m hm)))
          (sq_pos_of_pos (half_pos hω))).mpr (pow_le_pow_left₀ (half_pos hω).le (hother m hm) 2)
      calc
        _ ≤ ∑ m ∈ D, weight m * ((frequencyMagnitude k / 2) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hpoint m hm) (by dsimp only [weight]; positivity)
        _ = (∑ m ∈ D, weight m) * ((frequencyMagnitude k / 2) ^ 2)⁻¹ := (Finset.sum_mul ..).symm
        _ ≤ (2 * M) * ((frequencyMagnitude k / 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (sum_inv_frequency_sq_le_of_radius D hM hD) (by positivity)
        _ = _ := by field_simp [hω.ne']; ring
    let lo := S.filter fun m => frequencyMagnitude m ≤ M
    let hi := S.filter fun m => ¬(frequencyMagnitude m ≤ M)
    let swap := (Equiv.subLeft k).toEmbedding
    have hlo (m : WaveVector) (hm : m ∈ lo) : frequencyMagnitude m ≤ M := (Finset.mem_filter.mp hm).2
    have hhi (n : WaveVector) (hn : n ∈ hi.map swap) : frequencyMagnitude n ≤ M := by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
      obtain ⟨hmS, hnot⟩ := Finset.mem_filter.mp hm
      exact (min_le_iff.mp (hS m hmS)).resolve_left hnot
    have hswap : (∑ m ∈ hi, weight m * weight (k - m)) =
        ∑ n ∈ hi.map swap, weight n * weight (k - n) := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro m _
      change weight m * weight (k - m) = weight (k - m) * weight (k - (k - m))
      rw [show k - (k - m) = m by abel]
      exact mul_comm _ _
    calc
      _ = (∑ m ∈ lo, weight m * weight (k - m)) + ∑ m ∈ hi, weight m * weight (k - m) :=
        (Finset.sum_filter_add_sum_filter_not S (fun m => frequencyMagnitude m ≤ M)
          (fun m => weight m * weight (k - m))).symm
      _ = (∑ m ∈ lo, weight m * weight (k - m)) + ∑ n ∈ hi.map swap, weight n * weight (k - n) := by rw [hswap]
      _ ≤ (8 * M / frequencyMagnitude k ^ 2) + 8 * M / frequencyMagnitude k ^ 2 :=
        add_le_add (hsmall lo hlo) (hsmall (hi.map swap) hhi)
      _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [hM]) (sq_nonneg _)

#print axioms sum_inv_frequency_sq_convolution_le_of_small_input

end NavierStokes
