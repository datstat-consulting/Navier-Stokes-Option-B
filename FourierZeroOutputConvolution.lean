import FourierLattice

namespace NavierStokes

/-- At zero output the two input frequencies are opposite. Their inverse
    squared weights have a summable product, uniformly over finite lists. -/
theorem sum_inv_frequency_fourth_le (S : Finset WaveVector) :
    (∑ n ∈ S, (frequencyMagnitude n ^ 2)⁻¹ * (frequencyMagnitude n ^ 2)⁻¹) ≤
      (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi) := by
  classical
  let q : WaveVector := Pi.single 0 1
  have hq : q ≠ 0 := by
    intro h
    have h' := congrFun h 0
    simp [q] at h'
  have hqω : frequencyMagnitude q = 2 * Real.pi := by
    simp [frequencyMagnitude, waveLengthSq, q, Pi.single_apply]
  have hlower {n : WaveVector} (hn : n ≠ 0) : 2 * Real.pi ≤ frequencyMagnitude n := by
    have hcoord : ∃ i : Fin 3, n i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨i, hi⟩ := hcoord
    have hi₁ : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    exact (mul_one (2 * Real.pi)).symm.trans_le
      (mul_le_mul_of_nonneg_left (hi₁.trans (wave_coordinate_le n i)) (by positivity))
  let D := S.erase q
  have hpoint (n : WaveVector) (hn : n ∈ D) :
      (frequencyMagnitude n ^ 2)⁻¹ * (frequencyMagnitude n ^ 2)⁻¹ ≤
        4 * ((frequencyMagnitude n ^ 2)⁻¹ * (frequencyMagnitude (q - n) ^ 2)⁻¹) := by
    by_cases hn0 : n = 0
    · subst n
      simp [frequencyMagnitude, waveLengthSq]
    have hnq : q - n ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hn).symm
    have hωn : 0 < frequencyMagnitude n := (by positivity : 0 < 2 * Real.pi).trans_le (hlower hn0)
    have hωqn : 0 < frequencyMagnitude (q - n) := (by positivity : 0 < 2 * Real.pi).trans_le (hlower hnq)
    have htri : frequencyMagnitude (q - n) ≤ 2 * frequencyMagnitude n := by
      have h := frequencyMagnitude_sub_le q n
      rw [hqω] at h
      linarith [hlower hn0]
    have hsq : frequencyMagnitude (q - n) ^ 2 ≤ 4 * frequencyMagnitude n ^ 2 := by
      nlinarith [sq_nonneg (2 * frequencyMagnitude n - frequencyMagnitude (q - n))]
    have hinv : (4 * frequencyMagnitude n ^ 2)⁻¹ ≤ (frequencyMagnitude (q - n) ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).2 hsq
    have hmul := mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr (sq_nonneg (frequencyMagnitude n)))
    calc
      _ = 4 * ((frequencyMagnitude n ^ 2)⁻¹ * (4 * frequencyMagnitude n ^ 2)⁻¹) := by
        field_simp [hωn.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by norm_num)
  have hsub : S ⊆ insert q D := by
    intro n hn
    by_cases h : n = q
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hn⟩)
  have hsum := sum_inv_frequency_sq_convolution_le D hq
  calc
    _ ≤ ∑ n ∈ insert q D, (frequencyMagnitude n ^ 2)⁻¹ * (frequencyMagnitude n ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    _ = (frequencyMagnitude q ^ 2)⁻¹ * (frequencyMagnitude q ^ 2)⁻¹ +
        ∑ n ∈ D, (frequencyMagnitude n ^ 2)⁻¹ * (frequencyMagnitude n ^ 2)⁻¹ := by
      rw [Finset.sum_insert (show q ∉ D from by simp [D])]
    _ ≤ (frequencyMagnitude q ^ 2)⁻¹ * (frequencyMagnitude q ^ 2)⁻¹ +
        4 * ∑ n ∈ D, (frequencyMagnitude n ^ 2)⁻¹ * (frequencyMagnitude (q - n) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      have h := Finset.sum_le_sum hpoint
      linarith
    _ ≤ (frequencyMagnitude q ^ 2)⁻¹ * (frequencyMagnitude q ^ 2)⁻¹ +
        4 * (40 / frequencyMagnitude q) := by linarith
    _ = _ := by rw [hqω]; ring

end NavierStokes
