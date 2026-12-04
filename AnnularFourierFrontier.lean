import RecurrentFourierFrontier
import PeriodicDyadicBands

/-!
# Annular hits after a regular reset

A first Fourier mass crossing has a large contribution from a bounded
output block. Sorting that contribution into dyadic bands gives a hit
with uniform normalized energy and a freely prescribed lower scale.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

private noncomputable def dyadicBandMassConstant : ℝ := Real.sqrt ((8 / (2 * Real.pi) + 3) ^ 3)

noncomputable def annularFourierFrontier (ν : ℝ) : ℝ := ν / (24576 * dyadicBandMassConstant)

theorem annularFourierFrontier_pos {ν : ℝ} (hν : 0 < ν) : 0 < annularFourierFrontier ν := by
  unfold annularFourierFrontier dyadicBandMassConstant
  positivity

private theorem sum_two_pow_range (N : ℕ) : (∑ n ∈ Finset.range N, (2 : ℝ) ^ n) = (2 : ℝ) ^ N - 1 := by
  induction N with
  | zero => norm_num
  | succ N h => rw [Finset.sum_range_succ, h, pow_succ]; ring

private theorem dyadicBand_mass_le_of_energy {w : Space → Space} {j : ℤ} {δ : ℝ}
    (hscale : 1 ≤ periodicDyadicScale j) (hδ : 0 ≤ δ)
    (hE : periodicDyadicScale j * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy w k) ≤ δ ^ 2) :
    (∑ k ∈ periodicDyadicBandModes j, ‖velocityFourierCoeff w k‖) ≤
      dyadicBandMassConstant * periodicDyadicScale j * δ := by
  let A := periodicDyadicBandModes j
  let scale := periodicDyadicScale j
  let e := ∑ k ∈ A, velocityModeEnergy w k
  let C := dyadicBandMassConstant
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = (8 / (2 * Real.pi) + 3) ^ 3 := Real.sq_sqrt (by positivity)
  have he : 0 ≤ e := Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg w k
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (A.card : ℝ) * e := fourierMass_finset_sq_le_card_mul_modeEnergy w A
    _ ≤ (C ^ 2 * scale ^ 3) * e := mul_le_mul_of_nonneg_right
      (by rw [hCsq]; exact card_periodicDyadicBandModes_le hscale) he
    _ = (C * scale) ^ 2 * (scale * e) := by ring
    _ ≤ (C * scale) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
    _ = _ := by ring

/-- The dyadic scales that cover the selected frequencies sum to at most
    twice the upper cutoff. A larger total forces a band above its allowance. -/
private theorem exists_cutoffDyadicCover {L U : ℝ}
    (hL : 1 ≤ L) (hLU : 4 * L ≤ U) (Q : Finset WaveVector)
    (hQ : ∀ k ∈ Q, 4 * L ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ U) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, L ≤ periodicDyadicScale (n : ℤ) ∧ periodicDyadicScale (n : ℤ) ≤ U) ∧
      (∀ k ∈ Q, ∃ n ∈ S, k ∈ periodicDyadicBandModes (n : ℤ)) ∧
      (∑ n ∈ S, periodicDyadicScale (n : ℤ)) ≤ 2 * U := by
  classical
  have hU : 0 < U := (show 0 < 4 * L by linarith).trans_le hLU
  obtain ⟨J, hJ⟩ := exists_mem_Ico_zpow hU (by norm_num : (1 : ℝ) < 2)
  change periodicDyadicScale J ≤ U ∧ U < periodicDyadicScale (J + 1) at hJ
  have hJ₀ : 0 ≤ J := by
    by_contra! h
    have hsmall : periodicDyadicScale (J + 1) ≤ 1 := by
      simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono (show J + 1 ≤ 0 by omega)
    linarith only [hLU, hL, hJ.2.trans_le hsmall]
  let N := J.toNat + 1
  let S := (Finset.range N).filter (fun n : ℕ => L ≤ periodicDyadicScale (n : ℤ))
  have hSle (n : ℕ) (hn : n ∈ S) : periodicDyadicScale (n : ℤ) ≤ U := by
    have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact (periodicDyadicScale_mono (show (n : ℤ) ≤ J by dsimp only [N] at hn'; omega)).trans hJ.1
  have hshift (j : ℤ) : periodicDyadicScale (j + 1) = 2 * periodicDyadicScale j := by
    simp [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  have hcover (k : WaveVector) (hk : k ∈ Q) : ∃ n : ℕ, n ∈ S ∧ k ∈ periodicDyadicBandModes (n : ℤ) := by
    obtain ⟨j, hj⟩ := exists_mem_Ico_zpow ((show 0 < 4 * L by linarith).trans_le (hQ k hk).1)
      (by norm_num : (1 : ℝ) < 2)
    change periodicDyadicScale j ≤ frequencyMagnitude k ∧ frequencyMagnitude k < periodicDyadicScale (j + 1) at hj
    have hj₁ := hshift (j - 1)
    rw [sub_add_cancel] at hj₁
    have hlow : periodicDyadicScale (j - 1) < frequencyMagnitude k := by
      linarith only [periodicDyadicScale_pos (j - 1), hj₁, hj.1]
    have hhigh : frequencyMagnitude k < 4 * periodicDyadicScale (j - 1) := by
      rw [hshift j, hj₁] at hj
      linarith only [hj.2]
    have hL' : L ≤ periodicDyadicScale (j - 1) := by linarith only [hhigh, (hQ k hk).1]
    have h₀ : 0 ≤ j - 1 := by
      by_contra! hz
      have hsmall : periodicDyadicScale (j - 1) < 1 := by
        simpa only [periodicDyadicScale, zpow_zero] using
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hz
      exact (not_lt_of_ge (hL.trans hL')) hsmall
    have hJ' : j - 1 ≤ J := by
      by_contra! h
      have hle := periodicDyadicScale_mono (show J + 1 ≤ j - 1 by omega)
      exact (not_lt_of_ge (hQ k hk).2) ((hJ.2.trans_le hle).trans hlow)
    refine ⟨(j - 1).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
    · dsimp only [N]; omega
    · simpa only [Int.toNat_of_nonneg h₀] using hL'
    · simpa only [Int.toNat_of_nonneg h₀] using mem_periodicDyadicBandModes.mpr ⟨hlow, hhigh⟩
  refine ⟨S, fun n hn => ⟨(Finset.mem_filter.mp hn).2, hSle n hn⟩, hcover, ?_⟩
  calc
    _ ≤ ∑ n ∈ Finset.range N, periodicDyadicScale (n : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => (periodicDyadicScale_pos _).le)
    _ = (2 : ℝ) ^ N - 1 := by simpa only [periodicDyadicScale, zpow_natCast] using sum_two_pow_range N
    _ ≤ (2 : ℝ) ^ N := sub_le_self _ zero_le_one
    _ = 2 * periodicDyadicScale J := by
      dsimp only [N]
      rw [pow_succ, mul_comm, ← zpow_natCast, Int.toNat_of_nonneg hJ₀]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ.1 (by norm_num)

private theorem sum_le_of_dyadicBand_caps {Q : Finset WaveVector} {S : Finset ℕ}
    (hcover : ∀ k ∈ Q, ∃ n ∈ S, k ∈ periodicDyadicBandModes (n : ℤ))
    (g : WaveVector → ℝ) (hg : ∀ k ∈ Q, 0 ≤ g k) (cap : ℕ → ℝ)
    (hcap : ∀ n ∈ S, ∑ k ∈ Q ∩ periodicDyadicBandModes (n : ℤ), g k ≤ cap n) :
    (∑ k ∈ Q, g k) ≤ ∑ n ∈ S, cap n := by
  classical
  let index (k : WaveVector) : ℕ := if hk : k ∈ Q then Classical.choose (hcover k hk) else 0
  have hindex (k : WaveVector) (hk : k ∈ Q) : index k ∈ S ∧ k ∈ periodicDyadicBandModes (index k : ℤ) := by
    simpa only [index, dif_pos hk] using Classical.choose_spec (hcover k hk)
  have hsplit := Finset.sum_fiberwise_of_maps_to (fun k hk => (hindex k hk).1) g
  have hterm (n : ℕ) (hn : n ∈ S) :
      (∑ k ∈ Q.filter (fun k => index k = n), g k) ≤ cap n := by
    have hsubset : Q.filter (fun k => index k = n) ⊆ Q ∩ periodicDyadicBandModes (n : ℤ) := by
      intro k hk
      obtain ⟨hkQ, heq⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_inter.mpr ⟨hkQ, heq ▸ (hindex k hkQ).2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k hk _ => hg k (Finset.mem_inter.mp hk).1)).trans (hcap n hn)
  rw [← hsplit]
  exact Finset.sum_le_sum hterm

private theorem exists_dyadicBand_of_sum {L U allowance : ℝ}
    (hL : 1 ≤ L) (hLU : 4 * L ≤ U) (Q : Finset WaveVector)
    (hQ : ∀ k ∈ Q, 4 * L ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ U)
    (g : WaveVector → ℝ) (hg : ∀ k ∈ Q, 0 ≤ g k) (hall : 0 ≤ allowance)
    (hsum : 2 * U * allowance < ∑ k ∈ Q, g k) :
    ∃ j : ℤ, L ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U ∧
      periodicDyadicScale j * allowance < ∑ k ∈ Q ∩ periodicDyadicBandModes j, g k := by
  obtain ⟨S, hS, hcover, hscales⟩ := exists_cutoffDyadicCover hL hLU Q hQ
  by_contra! h
  have hsumCap := sum_le_of_dyadicBand_caps hcover g hg (fun n => periodicDyadicScale (n : ℤ) * allowance)
    (fun n hn => h n (hS n hn).1 (hS n hn).2)
  apply (not_le_of_gt hsum)
  calc
    _ ≤ ∑ n ∈ S, periodicDyadicScale (n : ℤ) * allowance := hsumCap
    _ = (∑ n ∈ S, periodicDyadicScale (n : ℤ)) * allowance := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hscales hall

/-- Above a dyadic floor, the inverse band scales are summable with a
    bound depending only on the floor. -/
private theorem sum_inv_periodicDyadicScale_le {L : ℝ} (hL : 0 < L) (S : Finset ℕ)
    (hS : ∀ n ∈ S, L ≤ periodicDyadicScale (n : ℤ)) :
    (∑ n ∈ S, (periodicDyadicScale (n : ℤ))⁻¹) ≤ 2 / L := by
  classical
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm : m ∈ S := Finset.min'_mem S hne
    let shift := S.image fun n => n - m
    have hmin (n : ℕ) (hn : n ∈ S) : m ≤ n := Finset.min'_le S n hn
    have hinj : Set.InjOn (fun n : ℕ => n - m) (↑S : Set ℕ) := by
      intro i hi j hj hij
      change i - m = j - m at hij
      have hi' := hmin i hi
      have hj' := hmin j hj
      omega
    have hgeo : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
      convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) using 1
      norm_num
    have htail : (∑ n ∈ shift, (1 / 2 : ℝ) ^ n) ≤ 2 :=
      (hgeo.summable.sum_le_tsum _ (fun n _ => by positivity)).trans_eq hgeo.tsum_eq
    have hfact (n : ℕ) (hn : n ∈ S) :
        (periodicDyadicScale (n : ℤ))⁻¹ = (periodicDyadicScale (m : ℤ))⁻¹ * (1 / 2 : ℝ) ^ (n - m) := by
      simp only [periodicDyadicScale, zpow_natCast, ← inv_pow, one_div, ← pow_add, Nat.add_sub_of_le (hmin n hn)]
    calc
      _ = (periodicDyadicScale (m : ℤ))⁻¹ * ∑ n ∈ shift, (1 / 2 : ℝ) ^ n := by
        rw [show (∑ n ∈ shift, (1 / 2 : ℝ) ^ n) = ∑ n ∈ S, (1 / 2 : ℝ) ^ (n - m) from Finset.sum_image hinj,
          Finset.mul_sum]
        exact Finset.sum_congr rfl hfact
      _ ≤ (periodicDyadicScale (m : ℤ))⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr (periodicDyadicScale_pos _).le)
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_comm _ 2]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hL (hS m hm)) (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact div_nonneg (by norm_num) hL.le

/-- A uniform bound on normalized annular energy controls the Fourier
    energy above a cutoff by the reciprocal of the cutoff. The bound is
    independent of the upper input frequency. -/
theorem sum_modeEnergy_le_of_dyadic_caps {w : Space → Space} {L U δ : ℝ} (hL : 1 ≤ L)
    (Q : Finset WaveVector) (hQ : ∀ k ∈ Q, 4 * L ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ U)
    (hcap : ∀ j : ℤ, L ≤ periodicDyadicScale j → periodicDyadicScale j ≤ U →
      periodicDyadicScale j * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy w k) ≤ δ ^ 2) :
    (∑ k ∈ Q, velocityModeEnergy w k) ≤ 2 / L * δ ^ 2 := by
  classical
  by_cases hne : Q.Nonempty
  · obtain ⟨k, hk⟩ := hne
    obtain ⟨S, hS, hcover, _⟩ := exists_cutoffDyadicCover hL ((hQ k hk).1.trans (hQ k hk).2) Q hQ
    have hcap' (n : ℕ) (hn : n ∈ S) :
        (∑ k ∈ Q ∩ periodicDyadicBandModes (n : ℤ), velocityModeEnergy w k) ≤
          (periodicDyadicScale (n : ℤ))⁻¹ * δ ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk => (Finset.mem_inter.mp hk).2)
        (fun k _ _ => velocityModeEnergy_nonneg w k)).trans ?_
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀' (periodicDyadicScale_pos _)).mpr (hcap n (hS n hn).1 (hS n hn).2)
    calc
      _ ≤ ∑ n ∈ S, (periodicDyadicScale (n : ℤ))⁻¹ * δ ^ 2 :=
        sum_le_of_dyadicBand_caps hcover _ (fun k _ => velocityModeEnergy_nonneg w k) _ hcap'
      _ = (∑ n ∈ S, (periodicDyadicScale (n : ℤ))⁻¹) * δ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sum_inv_periodicDyadicScale_le (zero_lt_one.trans_le hL) S (fun n hn => (hS n hn).1)) (sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

private theorem exists_dyadicBand_energy_of_mass {w : Space → Space} {L U δ : ℝ}
    (hL : 1 ≤ L) (hLU : 4 * L ≤ U) (hδ : 0 ≤ δ) (Q : Finset WaveVector)
    (hQ : ∀ k ∈ Q, 4 * L ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ U)
    (hmass : 2 * U * (dyadicBandMassConstant * δ) < ∑ k ∈ Q, ‖velocityFourierCoeff w k‖) :
    ∃ j : ℤ, L ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U ∧
      δ ^ 2 ≤ periodicDyadicScale j * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy w k := by
  classical
  obtain ⟨j, hjL, hjU, hband⟩ := exists_dyadicBand_of_sum hL hLU Q hQ
    (fun k => ‖velocityFourierCoeff w k‖) (fun k _ => norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hδ) hmass
  refine ⟨j, hjL, hjU, ?_⟩
  by_contra! h
  apply (not_le_of_gt hband)
  calc
    _ ≤ ∑ k ∈ periodicDyadicBandModes j, ‖velocityFourierCoeff w k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk => (Finset.mem_inter.mp hk).2) (fun _ _ _ => norm_nonneg _)
    _ ≤ dyadicBandMassConstant * periodicDyadicScale j * δ := dyadicBand_mass_le_of_energy (hL.trans hjL) hδ h.le
    _ = periodicDyadicScale j * (dyadicBandMassConstant * δ) := by ring

/-- A uniform allowance for the Fourier mass of each annulus. Exceeding
    the resulting bound on a finite frequency range forces one annulus
    to reach the normalized energy frontier. -/
theorem exists_uniform_dyadicBand_energy_of_mass :
    ∃ C > (0 : ℝ), ∀ {w : Space → Space} {L U δ : ℝ},
      1 ≤ L → 4 * L ≤ U → 0 ≤ δ → ∀ (Q : Finset WaveVector),
      (∀ k ∈ Q, 4 * L ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ U) →
      C * δ * U < ∑ k ∈ Q, ‖velocityFourierCoeff w k‖ →
      ∃ j : ℤ, L ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U ∧
        δ ^ 2 ≤ periodicDyadicScale j * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy w k := by
  refine ⟨2 * dyadicBandMassConstant, ?_, ?_⟩
  · unfold dyadicBandMassConstant
    positivity
  · intro w L U δ hL hLU hδ Q hQ hmass
    refine exists_dyadicBand_energy_of_mass hL hLU hδ Q hQ ?_
    calc
      2 * U * (dyadicBandMassConstant * δ) = 2 * dyadicBandMassConstant * δ * U := by ring
      _ < _ := hmass

/-- A large sum of gradient power in a bounded frequency block forces
    a uniform normalized energy hit on one dyadic band. -/
theorem exists_dyadicBand_energy_of_gradient {w : Space → Space} {L U δ : ℝ}
    (hL : 1 ≤ L) (hLU : 4 * L ≤ U) (Q : Finset WaveVector)
    (hQ : ∀ k ∈ Q, 4 * L ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ U)
    (hgrad : 2 * U * (16 * δ ^ 2) < ∑ k ∈ Q, frequencyMagnitude k ^ 2 * velocityModeEnergy w k) :
    ∃ j : ℤ, L ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U ∧
      δ ^ 2 ≤ periodicDyadicScale j * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy w k := by
  classical
  obtain ⟨j, hjL, hjU, hband⟩ := exists_dyadicBand_of_sum hL hLU Q hQ
    (fun k => frequencyMagnitude k ^ 2 * velocityModeEnergy w k)
    (fun k _ => mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg w k)) (by positivity) hgrad
  refine ⟨j, hjL, hjU, ?_⟩
  by_contra! h
  apply (not_le_of_gt hband)
  calc
    _ ≤ ∑ k ∈ Q ∩ periodicDyadicBandModes j, (4 * periodicDyadicScale j) ^ 2 * velocityModeEnergy w k :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (frequencyMagnitude_nonneg k) (mem_periodicDyadicBandModes.mp (Finset.mem_inter.mp hk).2).2.le 2)
        (velocityModeEnergy_nonneg w k)
    _ ≤ ∑ k ∈ periodicDyadicBandModes j, (4 * periodicDyadicScale j) ^ 2 * velocityModeEnergy w k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk => (Finset.mem_inter.mp hk).2)
        (fun k _ _ => mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg w k))
    _ = (16 * periodicDyadicScale j) * (periodicDyadicScale j *
        ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy w k) := by rw [← Finset.mul_sum]; ring
    _ ≤ (16 * periodicDyadicScale j) * δ ^ 2 :=
      mul_le_mul_of_nonneg_left h.le (mul_nonneg (by norm_num) (periodicDyadicScale_pos j).le)
    _ = _ := by ring

/-- Every regular reset admits a later annular hit at arbitrarily large
    scale, with the same positive normalized energy threshold. -/
theorem FiniteTerminalTime.exists_annular_fourierFrontier_after_reset
    {T ν r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (lower : ℝ) :
    ∃ s ∈ Ioo r T, ∃ j : ℤ, max 1 lower ≤ periodicDyadicScale j ∧
      (annularFourierFrontier ν) ^ 2 ≤ periodicDyadicScale j *
        ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, s)) k := by
  let L := max 1 lower
  let F := waveBox ⌈(4 * L) / (2 * Real.pi)⌉₊
  let m := fourierMass (velocityFourierCoeff (fun x => u (x, r)))
  let B := max (ν * (4 * L)) (max (2 * m) (8 * (F.card : ℝ) * (1 + cellEnergy 0 u₀)))
  let U := 768 * (B / ν)
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hB : 0 < B := (mul_pos hν (by positivity)).trans_le (le_max_left _ _)
  have hstart : m ≤ B / 2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((mul_comm m 2).le.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hF : (F.card : ℝ) * (1 + cellEnergy 0 u₀) ≤ B / 8 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by
    calc
      _ = 8 * (F.card : ℝ) * (1 + cellEnergy 0 u₀) := by ring
      _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨s, hs, _, _, Q, hQF, hQhi, _, hgrowth⟩ := hT.exists_first_bounded_fourierMass_crossing hu hν hr hB F hF hstart
  have hLU : 4 * L ≤ U := by
    have hl : 4 * L ≤ B / ν := (le_div_iff₀ hν).mpr ((mul_comm _ _).le.trans (le_max_left _ _))
    exact hl.trans (le_mul_of_one_le_left (div_nonneg hB.le hν.le) (by norm_num))
  have hQ (k : WaveVector) (hk : k ∈ Q) : 4 * L ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ U := by
    refine ⟨?_, (hQhi k hk).le⟩
    by_contra! h
    have hfreq : Real.sqrt (waveLengthSq k) ≤ 4 * L / (2 * Real.pi) :=
      (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        (by simpa only [frequencyMagnitude, mul_comm (2 * Real.pi)] using h.le)
    have hkF : k ∈ F := mem_waveBox.mpr (fun i => (wave_coordinate_le k i).trans (hfreq.trans (Nat.le_ceil _)))
    exact Finset.disjoint_left.mp hQF hk hkF
  have hmass : B / 8 ≤ ∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, s)) k‖ := by
    have hnonneg : 0 ≤ ∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, r)) k‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hgrowth, hnonneg]
  have hC : 0 < dyadicBandMassConstant := by unfold dyadicBandMassConstant; positivity
  have hfactor : 2 * U * (dyadicBandMassConstant * annularFourierFrontier ν) = B / 16 := by
    dsimp only [U, annularFourierFrontier]
    field_simp [hν.ne', hC.ne']
    ring
  obtain ⟨j, hj, _, he⟩ := exists_dyadicBand_energy_of_mass hL hLU (annularFourierFrontier_pos hν).le Q hQ
    (hfactor.trans_lt ((show B / 16 < B / 8 by linarith only [hB]).trans_le hmass))
  exact ⟨s, hs, j, hj, he⟩

end NavierStokes
