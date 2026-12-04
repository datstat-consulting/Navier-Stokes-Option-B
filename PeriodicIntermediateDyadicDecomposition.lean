import PeriodicRecordedAffineTerminalExterior
import PeriodicAffineReceiverRootAnchor

open Set
open scoped ContDiff

namespace NavierStokes

private theorem intermediateDyadicScale_succ (j : ℤ) :
    periodicDyadicScale (j + 1) = 2 * periodicDyadicScale j := by
  simp [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]

/-- The sharp half-open dyadic bin restricted to the physical frequency
    interval `(L, U]`. -/
noncomputable def periodicIntermediateDyadicModes (L U : ℝ) (j : ℤ) : Finset WaveVector :=
  (annularCutoffModes U \ annularCutoffModes L).filter
    (fun k => periodicDyadicScale j ≤ frequencyMagnitude k ∧
      frequencyMagnitude k < periodicDyadicScale (j + 1))

theorem mem_periodicIntermediateDyadicModes {L U : ℝ} {j : ℤ} {k : WaveVector} :
    k ∈ periodicIntermediateDyadicModes L U j ↔
      L < frequencyMagnitude k ∧ frequencyMagnitude k ≤ U ∧
        periodicDyadicScale j ≤ frequencyMagnitude k ∧ frequencyMagnitude k < 2 * periodicDyadicScale j := by
  classical
  simp only [periodicIntermediateDyadicModes, Finset.mem_filter, Finset.mem_sdiff,
    mem_annularCutoffModes, intermediateDyadicScale_succ]
  constructor
  · rintro ⟨⟨⟨hk, hu⟩, hnot⟩, hlo, hhi⟩
    exact ⟨lt_of_not_ge (fun h => hnot ⟨hk, h⟩), hu, hlo, hhi⟩
  · rintro ⟨hl, hu, hlo, hhi⟩
    have hk : k ≠ 0 := by
      intro hk
      subst k
      simp only [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hlo
      exact (periodicDyadicScale_pos j).not_ge hlo
    exact ⟨⟨⟨hk, hu⟩, fun h => hl.not_ge h.2⟩, hlo, hhi⟩

theorem neg_mem_periodicIntermediateDyadicModes (L U : ℝ) (j : ℤ) (k : WaveVector) :
    -k ∈ periodicIntermediateDyadicModes L U j ↔ k ∈ periodicIntermediateDyadicModes L U j := by
  simp only [mem_periodicIntermediateDyadicModes, frequencyMagnitude_neg]

theorem disjoint_periodicIntermediateDyadicModes (L U : ℝ) {j l : ℤ} (hjl : j ≠ l) :
    Disjoint (periodicIntermediateDyadicModes L U j) (periodicIntermediateDyadicModes L U l) := by
  refine Finset.disjoint_left.mpr fun k hj hl => ?_
  obtain ⟨_, _, hjlo, hjhi⟩ := mem_periodicIntermediateDyadicModes.mp hj
  obtain ⟨_, _, hllo, hlhi⟩ := mem_periodicIntermediateDyadicModes.mp hl
  rcases lt_or_gt_of_ne hjl with h | h
  · rw [← intermediateDyadicScale_succ] at hjhi
    exact hjhi.not_ge ((periodicDyadicScale_mono (show j + 1 ≤ l by omega)).trans hllo)
  · rw [← intermediateDyadicScale_succ] at hlhi
    exact hlhi.not_ge ((periodicDyadicScale_mono (show l + 1 ≤ j by omega)).trans hjlo)

private theorem periodicLowFrequencyVelocity_sub_eq_intermediate_sum
    {L U : ℝ} (hLU : L ≤ U) (S : Finset ℤ)
    (hS : S.biUnion (periodicIntermediateDyadicModes L U) =
      annularCutoffModes U \ annularCutoffModes L)
    (w : Space → Space) :
    periodicLowFrequencyVelocity U w - periodicLowFrequencyVelocity L w =
      fun x => ∑ j ∈ S, periodicTerminalAnnularVelocity (periodicIntermediateDyadicModes L U j) w x := by
  classical
  have hsub : annularCutoffModes L ⊆ annularCutoffModes U := fun k hk =>
    mem_annularCutoffModes.mpr ⟨(mem_annularCutoffModes.mp hk).1, (mem_annularCutoffModes.mp hk).2.trans hLU⟩
  funext x i
  let f (k : WaveVector) := velocityFourierCoeff w k i * modeCharacter k x
  change (∑ k ∈ annularCutoffModes U, f k).re - (∑ k ∈ annularCutoffModes L, f k).re =
    ((∑ j ∈ S, periodicTerminalAnnularVelocity (periodicIntermediateDyadicModes L U j) w x) : Space) i
  simp only [Finset.sum_apply, periodicTerminalAnnularVelocity, scalarPolynomial,
    show ∀ k, velocityFourierCoeff w k i * modeCharacter k x = f k from fun _ => rfl]
  rw [← Complex.sub_re, ← Finset.sum_sdiff hsub (f := f), add_sub_cancel_right, ← hS, Finset.sum_biUnion]
  · rw [Complex.re_sum]
  · intro j hj l hl hjl
    exact disjoint_periodicIntermediateDyadicModes L U hjl

/-- The intermediate physical band splits into nonempty, disjoint bins
    with a uniformly summable squared scale budget. The corresponding
    projected velocities reconstruct the exact difference of low cutoffs. -/
theorem exists_periodicIntermediateDyadic_decomposition
    {L U : ℝ} (hL : 1 ≤ L) (hLU : L < U) :
    ∃ S : Finset ℤ,
      (∀ j ∈ S, 0 ≤ j ∧ L / 2 ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U) ∧
      (∀ j ∈ S, (periodicIntermediateDyadicModes L U j).Nonempty) ∧
      S.biUnion (periodicIntermediateDyadicModes L U) = annularCutoffModes U \ annularCutoffModes L ∧
      (∑ j ∈ S, periodicDyadicScale j ^ 2) ≤ 4 * U ^ 2 ∧
      ∀ w : Space → Space,
        periodicLowFrequencyVelocity U w - periodicLowFrequencyVelocity L w =
          fun x => ∑ j ∈ S, periodicTerminalAnnularVelocity (periodicIntermediateDyadicModes L U j) w x := by
  classical
  have hU : 0 < U := (zero_lt_one.trans_le hL).trans hLU
  obtain ⟨J, hJ⟩ := exists_mem_Ico_zpow hU (by norm_num : (1 : ℝ) < 2)
  change periodicDyadicScale J ≤ U ∧ U < periodicDyadicScale (J + 1) at hJ
  let S := (Finset.Icc 0 J).filter (fun j => (periodicIntermediateDyadicModes L U j).Nonempty)
  have hScales (j : ℤ) (hj : j ∈ S) :
      0 ≤ j ∧ L / 2 ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U := by
    obtain ⟨hj', ⟨k, hk⟩⟩ := Finset.mem_filter.mp hj
    have hfreq := mem_periodicIntermediateDyadicModes.mp hk
    have hj'' := Finset.mem_Icc.mp hj'
    exact ⟨hj''.1, by linarith only [hfreq.1, hfreq.2.2.2],
      (periodicDyadicScale_mono hj''.2).trans hJ.1⟩
  have hPartition : S.biUnion (periodicIntermediateDyadicModes L U) =
      annularCutoffModes U \ annularCutoffModes L := by
    ext k
    constructor
    · intro hk
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hk
      exact (Finset.mem_filter.mp hj).1
    · intro hk
      obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hk
      obtain ⟨hn, hUpper⟩ := mem_annularCutoffModes.mp hu
      have hLower : L < frequencyMagnitude k := lt_of_not_ge fun h => hl (mem_annularCutoffModes.mpr ⟨hn, h⟩)
      obtain ⟨j, hj⟩ := exists_mem_Ico_zpow ((zero_lt_one.trans_le hL).trans hLower) (by norm_num : (1 : ℝ) < 2)
      change periodicDyadicScale j ≤ frequencyMagnitude k ∧ frequencyMagnitude k < periodicDyadicScale (j + 1) at hj
      have hBin := mem_periodicIntermediateDyadicModes.mpr
        ⟨hLower, hUpper, hj.1, (intermediateDyadicScale_succ j) ▸ hj.2⟩
      have hj₀ : 0 ≤ j := by
        by_contra! hj₀
        have hSmall : periodicDyadicScale (j + 1) ≤ 1 := by
          simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono (show j + 1 ≤ 0 by omega)
        exact (hj.2.trans_le hSmall).not_ge (hL.trans hLower.le)
      have hjJ : j ≤ J := by
        by_contra! hjJ
        exact hJ.2.not_ge ((periodicDyadicScale_mono (show J + 1 ≤ j by omega)).trans (hj.1.trans hUpper))
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj₀, hjJ⟩, ⟨k, hBin⟩⟩, hBin⟩
  have hScaleSum := sum_periodicDyadicScale_le_two_mul_of_le S hU.le
    (fun j hj => (hScales j hj).1) (fun j hj => (hScales j hj).2.2)
  have hSquares : (∑ j ∈ S, periodicDyadicScale j ^ 2) ≤ 4 * U ^ 2 := by
    calc
      _ ≤ ∑ j ∈ S, U * periodicDyadicScale j := Finset.sum_le_sum fun j hj => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hScales j hj).2.2 (periodicDyadicScale_pos j).le
      _ = U * ∑ j ∈ S, periodicDyadicScale j := (Finset.mul_sum ..).symm
      _ ≤ U * (2 * U) := mul_le_mul_of_nonneg_left hScaleSum hU.le
      _ ≤ _ := by nlinarith only [sq_nonneg U]
  exact ⟨S, hScales, fun j hj => (Finset.mem_filter.mp hj).2, hPartition, hSquares,
    periodicLowFrequencyVelocity_sub_eq_intermediate_sum hLU.le S hPartition⟩

/-- Differentiating the finite partition keeps the same physical
    intermediate sections and the same root snapshot. -/
theorem fderiv_periodicLowFrequencyVelocity_sub_eq_intermediate_sum
    {L U : ℝ} (hLU : L ≤ U) (S : Finset ℤ)
    (hS : S.biUnion (periodicIntermediateDyadicModes L U) =
      annularCutoffModes U \ annularCutoffModes L)
    (w : Space → Space) (x : Space) :
    fderiv ℝ (periodicLowFrequencyVelocity U w) x - fderiv ℝ (periodicLowFrequencyVelocity L w) x =
      ∑ j ∈ S, fderiv ℝ (periodicTerminalAnnularVelocity (periodicIntermediateDyadicModes L U j) w) x := by
  have hdu := (smooth_periodicLowFrequencyVelocity U w).differentiable (by simp) x
  have hdl := (smooth_periodicLowFrequencyVelocity L w).differentiable (by simp) x
  have hds := HasFDerivAt.fun_sum (fun j (_ : j ∈ S) =>
    ((smooth_periodicTerminalAnnularVelocity (periodicIntermediateDyadicModes L U j) w).differentiable
      (by simp) x).hasFDerivAt)
  calc
    _ = fderiv ℝ (periodicLowFrequencyVelocity U w - periodicLowFrequencyVelocity L w) x :=
      (hdu.hasFDerivAt.sub hdl.hasFDerivAt).fderiv.symm
    _ = _ := by
      rw [periodicLowFrequencyVelocity_sub_eq_intermediate_sum hLU S hS w]
      exact hds.fderiv

#print axioms exists_periodicIntermediateDyadic_decomposition
#print axioms fderiv_periodicLowFrequencyVelocity_sub_eq_intermediate_sum

end NavierStokes
