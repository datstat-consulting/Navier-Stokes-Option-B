import PeriodicAffineSampledReceiverAmplitude

open Set

namespace NavierStokes

/-- The smooth analysis/synthesis gate of a finite dyadic shell selection. -/
noncomputable def periodicDyadicReceiverSquareGate (J : Finset ℤ) (n : WaveVector) : ℂ :=
  ∑ j ∈ J, (periodicDyadicBand j n : ℂ) ^ 2

private def neighboringReceiverShells (k : ℤ) (J : Finset ℤ) : Finset ℤ :=
  J.filter fun j => k - 1 ≤ j ∧ j ≤ k + 1

private theorem neighboringReceiverShells_card_le (k : ℤ) (J : Finset ℤ) :
    (neighboringReceiverShells k J).card ≤ 3 := by
  have hsub : neighboringReceiverShells k J ⊆ ({k - 1, k, k + 1} : Finset ℤ) := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine (Finset.card_le_card hsub).trans_eq ?_
  have h₁ : k - 1 ≠ k := by omega
  have h₂ : k - 1 ≠ k + 1 := by omega
  have h₃ : k ≠ k + 1 := by omega
  simp [h₁, h₂, h₃]

private theorem periodicDyadicReceiverSquareGate_eq_neighboring_of_mem (k : ℤ) (J : Finset ℤ)
    {n : WaveVector} (hn : n ∈ periodicDyadicBandModes k) :
    periodicDyadicReceiverSquareGate J n = periodicDyadicReceiverSquareGate (neighboringReceiverShells k J) n := by
  unfold periodicDyadicReceiverSquareGate
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro j hj hnot
  have hgap : j + 2 ≤ k ∨ k + 2 ≤ j := by
    have h : ¬ (k - 1 ≤ j ∧ j ≤ k + 1) := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    omega
  have hd : Disjoint (periodicDyadicBandModes k) (periodicDyadicBandModes j) := by
    rcases hgap with h | h
    · exact (periodicDyadicBandModes_disjoint_of_gap h).symm
    · exact periodicDyadicBandModes_disjoint_of_gap h
  have hz : n ∉ periodicDyadicBandModes j := fun hj' => Finset.disjoint_left.mp hd hn hj'
  simp [periodicDyadicBand_eq_zero_of_notMem hz]

private theorem forwardDiff_iter_finset_sum {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (d : WaveVector) (r : ℕ) (f : ι → WaveVector → ℂ) (n : WaveVector) :
    ((fwdDiff d)^[r] (fun x => ∑ j ∈ J, f j x)) n = ∑ j ∈ J, ((fwdDiff d)^[r] (f j)) n := by
  induction J using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_apply] using map_iterate_fwdDiff
      (0 : ℂ →+ ℂ) d (fun _ => (0 : ℂ)) r n
  | insert a J ha ih =>
    simp only [Finset.sum_insert ha]
    change ((fwdDiff d)^[r] (f a + (fun x => ∑ j ∈ J, f j x))) n = _
    rw [fwdDiff_iter_add, Pi.add_apply, ih]

private theorem periodicDyadicReceiverSquareGate_neighboring_difference_bounds (m : ℕ) :
    ∃ G ≥ (0 : ℝ), ∀ (k : ℤ) (J : Finset ℤ) {r : ℕ}, r ≤ m → ∀ (l : Fin 3) (n : WaveVector),
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r]
        (periodicDyadicReceiverSquareGate (neighboringReceiverShells k J))) n‖ ≤
          G / periodicDyadicScale k ^ r := by
  classical
  choose D hD hBand using norm_periodicDyadicBand_iterate_axis_fwdDiff_le
  let M := ∑ r ∈ Finset.range (m + 1), D r
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ => hD r
  have hDM {r : ℕ} (hr : r ≤ m) : D r ≤ M :=
    Finset.single_le_sum (fun t _ => hD t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  refine ⟨3 * (4 : ℝ) ^ m * M ^ 2, by positivity, ?_⟩
  intro k J r hr l n
  let R := periodicDyadicScale k
  let d : WaveVector := Pi.single l 1
  let K := neighboringReceiverShells k J
  let p (j : ℤ) (a : WaveVector) : ℂ := periodicDyadicBand j a
  let w (j : ℤ) (a : WaveVector) := p j a ^ 2
  have hR : 0 < R := periodicDyadicScale_pos k
  have hp (j : ℤ) (a : ℕ) (ha : a ≤ r) (b : WaveVector) :
      ‖((fwdDiff d)^[a] (p j)) b‖ ≤ M * (periodicDyadicScale j)⁻¹ ^ a := by
    rw [show ((fwdDiff d)^[a] (p j)) b = (↑(((fwdDiff d)^[a] (periodicDyadicBand j)) b) : ℂ) from
      map_iterate_fwdDiff Complex.ofRealHom.toAddMonoidHom d (periodicDyadicBand j) a b, Complex.norm_real]
    calc
      _ ≤ D a / periodicDyadicScale j ^ a := hBand a l j b
      _ ≤ M / periodicDyadicScale j ^ a := div_le_div_of_nonneg_right (hDM (ha.trans hr))
        (pow_nonneg (periodicDyadicScale_pos j).le a)
      _ = _ := by rw [div_eq_mul_inv, inv_pow]
  have hw (j : ℤ) (hj : j ∈ K) :
      ‖((fwdDiff d)^[r] (w j)) n‖ ≤ (4 : ℝ) ^ m * M ^ 2 / R ^ r := by
    have hj₁ : k - 1 ≤ j := (Finset.mem_filter.mp hj).2.1
    have hscale : R / 2 ≤ periodicDyadicScale j := by
      have h : periodicDyadicScale (k - 1) = R / 2 := by
        simp only [R, periodicDyadicScale, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      exact h ▸ periodicDyadicScale_mono hj₁
    have hinv : (periodicDyadicScale j)⁻¹ ≤ 2 / R := by
      have h := (inv_le_inv₀ (periodicDyadicScale_pos j) (half_pos hR)).2 hscale
      simpa only [inv_div] using h
    have hDiff := norm_iterate_fwdDiff_mul_le d (inv_nonneg.mpr (periodicDyadicScale_pos j).le)
      hM hM (hp j) (hp j) n
    calc
      _ ≤ (2 : ℝ) ^ r * M * M * (periodicDyadicScale j)⁻¹ ^ r := by
        rw [show w j = p j * p j from funext fun a => pow_two (p j a)]
        exact hDiff
      _ ≤ (2 : ℝ) ^ r * M * M * (2 / R) ^ r := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr (periodicDyadicScale_pos j).le) hinv _) (by positivity)
      _ = (4 : ℝ) ^ r * M ^ 2 / R ^ r := by
        rw [div_pow, show (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r from
          by simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using mul_pow (2 : ℝ) 2 r]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (sq_nonneg _)) (by positivity)
  change ‖((fwdDiff d)^[r] (fun x => ∑ j ∈ K, w j x)) n‖ ≤ _
  rw [forwardDiff_iter_finset_sum]
  calc
    _ ≤ ∑ j ∈ K, ‖((fwdDiff d)^[r] (w j)) n‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ K, (4 : ℝ) ^ m * M ^ 2 / R ^ r := Finset.sum_le_sum hw
    _ = (K.card : ℝ) * ((4 : ℝ) ^ m * M ^ 2 / R ^ r) := by simp [nsmul_eq_mul]
    _ ≤ 3 * ((4 : ℝ) ^ m * M ^ 2 / R ^ r) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast neighboringReceiverShells_card_le k J) (by positivity)
    _ = _ := by ring

/-- On any fixed analysis shell the selected square gate agrees with a
    smooth symbol whose rescaled differences are uniform over the selection. -/
theorem exists_periodicDyadicReceiverSquareGate_shell_difference_bounds (m : ℕ) :
    ∃ G ≥ (0 : ℝ), ∀ (k : ℤ) (J : Finset ℤ), ∃ symbol : WaveVector → ℂ,
      (∀ n ∈ periodicDyadicBandModes k, symbol n = periodicDyadicReceiverSquareGate J n) ∧
      (∀ r ≤ m, ∀ (l : Fin 3) (n : WaveVector),
        ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] symbol) n‖ ≤ G / periodicDyadicScale k ^ r) := by
  obtain ⟨G, hG, hDiff⟩ := periodicDyadicReceiverSquareGate_neighboring_difference_bounds m
  exact ⟨G, hG, fun k J => ⟨periodicDyadicReceiverSquareGate (neighboringReceiverShells k J),
    fun _ hn => (periodicDyadicReceiverSquareGate_eq_neighboring_of_mem k J hn).symm, fun _ hr => hDiff k J hr⟩⟩

/-- A finite selection of squared smooth dyadic bands gives a receiver kernel
    with spatial decay uniform over the selected shell list. -/
theorem norm_periodicAffineReceiverFourierKernel_squareGate_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (J : Finset ℤ),
      (∀ n ∈ periodicDyadicBandModes k, n ∉ E → periodicDyadicReceiverSquareGate J n = 0) →
      ∀ (q : WaveVector) (i j : Fin 3) (x : PacketTorus),
        let R := periodicDyadicScale k
        ‖periodicAffineReceiverFourierKernel k E (periodicDyadicReceiverSquareGate J) q i j x‖ ≤
          C * (R * Real.sqrt R) / (1 + R * ‖x‖) ^ m := by
  obtain ⟨C, hC, hDecay⟩ := norm_periodicAffineReceiverFourierKernel_le_of_gate_differences m
  obtain ⟨G, hG, hDiff⟩ := periodicDyadicReceiverSquareGate_neighboring_difference_bounds m
  refine ⟨C * G, mul_nonneg hC hG, ?_⟩
  intro k hk E J hg q i j x R
  let g := periodicDyadicReceiverSquareGate (neighboringReceiverShells k J)
  have hlocal (n : WaveVector) (hn : n ∈ periodicDyadicBandModes k) : periodicDyadicReceiverSquareGate J n = g n :=
    periodicDyadicReceiverSquareGate_eq_neighboring_of_mem k J hn
  have hK : periodicAffineReceiverFourierKernel k E (periodicDyadicReceiverSquareGate J) q i j x =
      periodicAffineReceiverFourierKernel k E g q i j x := by
    unfold periodicAffineReceiverFourierKernel
    exact Finset.sum_congr rfl fun n hn => by
      rw [periodicAffineReceiverKernelAmplitude, periodicAffineReceiverKernelAmplitude, hlocal n (Finset.mem_inter.mp hn).1]
  rw [hK]
  exact hDecay hk E g hG (fun n hn he => (hlocal n hn).symm.trans (hg n hn he))
    (fun _ hr => hDiff k J hr) q i j x

end NavierStokes
