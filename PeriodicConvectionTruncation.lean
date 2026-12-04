import PeriodicConvectionWorkBounds
import FourierConvection
import RegularPrefixFourier
import Restart

/-!
# Uniform truncation of periodic convection work

The shell cutoff controls the signed transition work for every bounded
selector, with one additional spatial derivative in the discarded slot.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

local notation "convectionAnalysisBox" => periodicDyadicConvectionAnalysisBox

private theorem sqrt_shell_power_tail_le (p N : ℕ) (S : Finset ℕ) (hS : ∀ k ∈ S, N ≤ k)
    (u : PeriodicMeanZeroL2) {B : ℝ} (hB : 0 ≤ B)
    (hpow : periodicDyadicCoefficientPower (p + 1) univ (periodicDyadicGaussianIsometry u) ≤
      ENNReal.ofReal (B ^ 2)) :
    Real.sqrt (∑ k ∈ S, (((2 : ℝ) ^ k) ^ p * ‖periodicDyadicUnmaskedShellCoefficients k u‖) ^ 2) ≤
      (2 : ℝ)⁻¹ ^ N * B := by
  let q := (2 : ℝ)⁻¹ ^ N
  have hq : 0 ≤ q := by positivity
  let highPower := ∑ k ∈ S, (((2 : ℝ) ^ k) ^ (p + 1) * ‖periodicDyadicUnmaskedShellCoefficients k u‖) ^ 2
  refine le_trans (b := Real.sqrt (q ^ 2 * highPower)) (Real.sqrt_le_sqrt ?_) ?_
  · dsimp only [highPower]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hsc : (2 : ℝ) ^ N ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (hS k hk)
    have hqc : 1 ≤ q * (2 : ℝ) ^ k := by
      dsimp only [q]
      rw [inv_pow, inv_mul_eq_div]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa using hsc)
    have hW : 0 ≤ ((2 : ℝ) ^ k) ^ p * ‖periodicDyadicUnmaskedShellCoefficients k u‖ := by positivity
    have hterm := mul_le_mul_of_nonneg_right hqc hW
    rw [one_mul] at hterm
    have hp : q * ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k) ^ p * ‖periodicDyadicUnmaskedShellCoefficients k u‖) =
        q * (((2 : ℝ) ^ k) ^ (p + 1) * ‖periodicDyadicUnmaskedShellCoefficients k u‖) := by
      rw [pow_succ]
      ring
    rw [hp] at hterm
    rw [← mul_pow]
    exact pow_le_pow_left₀ hW hterm _
  · rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
    exact mul_le_mul_of_nonneg_left (sqrt_sum_periodicDyadicCoefficient_norm_sq_le (p + 1) S u B hB hpow) hq

/-- Weighted coefficient norms of each input and the output bound the
    selected convection form on separate finite shell lists. -/
theorem norm_convectionAnalysisBox_le :
    ∃ C ≥ (0 : ℝ), ∀ (S : Fin 3 → Finset ℕ) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
      (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ∀ B : Fin 3 → ℝ, (∀ i, 0 ≤ B i) →
      (∀ i j, Real.sqrt (∑ k ∈ S i, (((2 : ℝ) ^ k) ^ periodicConvectionAnalysisWeight i *
        ‖periodicDyadicUnmaskedShellCoefficients k (f i j)‖) ^ 2) ≤ B i) →
      ‖convectionAnalysisBox (S 0) (S 1) (S 2) f w‖ ≤ C * (B 0 * B 1 * B 2) := by
  obtain ⟨C, hC, h⟩ := norm_sum_periodicDyadicSelectedConvectionForm_le 0
  refine ⟨27 * C, by positivity, ?_⟩
  intro S f w hw B hB hnorm
  let T (i j l : Fin 3) := ∑ a ∈ S 0, ∑ b ∈ S 1, ∑ c ∈ S 2,
    periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)]
      ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)]
      ![periodicDyadicUnmaskedShellCoefficients a (f 0 i), periodicDyadicUnmaskedShellCoefficients b (f 1 j),
        periodicDyadicUnmaskedShellCoefficients c (f 2 l)] (w a b c)
  have hphase (a b c : ℕ) (z : PacketTriple) (hz : periodicDyadicConvectionPhaseDistance
      (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < 0) : w a b c z = 0 := by
    apply False.elim (not_lt_of_ge ?_ hz)
    have ha := periodicDyadicScale_pos (a : ℤ)
    have hb := periodicDyadicScale_pos (b : ℤ)
    have hc := periodicDyadicScale_pos (c : ℤ)
    unfold periodicDyadicConvectionPhaseDistance frequencyMagnitude
    dsimp only
    positivity
  have hT (i j l : Fin 3) : ‖T i j l‖ ≤ C * B 0 * B 1 * B 2 := by
    let e : Fin 3 → ComplexVelocity := ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)]
    have hsing (k : Fin 3) : ‖(Pi.single k (1 : ℂ) : ComplexVelocity)‖ = 1 := by rw [Pi.norm_single, norm_one]
    have he₀ : ‖e 0‖ = 1 := hsing i
    have he₁ : ‖e 1‖ = 1 := hsing j
    have he₂ : ‖e 2‖ = 1 := hsing l
    have hs := h (S 0) (S 1) (S 2) e ![fun k => periodicDyadicUnmaskedShellCoefficients k (f 0 i),
        fun k => periodicDyadicUnmaskedShellCoefficients k (f 1 j),
        fun k => periodicDyadicUnmaskedShellCoefficients k (f 2 l)]
      (L := 0) le_rfl w hw hphase
    simp only [pow_zero, div_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      he₀, he₁, he₂, mul_one] at hs
    have h₀ := hnorm 0 i
    have h₁ := hnorm 1 j
    have h₂ := hnorm 2 l
    simp only [periodicConvectionAnalysisWeight, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, if_false, if_true, pow_zero, one_mul] at h₀ h₁ h₂
    exact hs.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₀ hC) h₁ (Real.sqrt_nonneg _)
      (mul_nonneg hC (hB 0))) h₂ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hC (hB 0)) (hB 1)))
  change ‖∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, T i j l‖ ≤ _
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ‖T i j l‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ∑ _ : Fin 3, C * B 0 * B 1 * B 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hT i j l
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The unweighted full analysis power is exactly the physical square
    norm by the dyadic isometry. -/
theorem periodicDyadicCoefficientPower_zero_univ (u : PeriodicMeanZeroL2) :
    periodicDyadicCoefficientPower 0 univ (periodicDyadicGaussianIsometry u) = ENNReal.ofReal (‖u‖ ^ 2) := by
  let v := periodicDyadicGaussianIsometry u
  have he (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  change periodicDyadicCoefficientPower 0 univ v = _
  rw [← periodicDyadicGaussianIsometry.norm_map u, ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  simp only [periodicDyadicCoefficientPower, pow_zero, Complex.ofReal_one, one_mul, Measure.restrict_univ, ENNReal.rpow_two, he, v]

/-- On the retained shells, unweighted section norms control the selected
    work uniformly over all bounded measurable selectors. -/
theorem norm_periodicDyadicConvectionAnalysisSum_le_of_bounded_shells_pow :
    ∃ C ≥ (0 : ℝ), ∀ (N : ℕ) (S : Finset ℕ) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
      (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k ∈ S, k ≤ N) → (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ∀ B : Fin 3 → ℝ, (∀ i, 0 ≤ B i) → (∀ i j, ‖f i j‖ ≤ B i) →
      ‖periodicDyadicConvectionAnalysisSum S f w‖ ≤ C * ((2 : ℝ) ^ N) ^ 4 * (B 0 * B 1 * B 2) := by
  obtain ⟨C, hC, h⟩ := norm_convectionAnalysisBox_le
  refine ⟨C, hC, ?_⟩
  intro N S f w hS hw B hB hf
  let R := (2 : ℝ) ^ N
  have hR : 0 ≤ R := by positivity
  let D (i : Fin 3) := R ^ periodicConvectionAnalysisWeight i * B i
  have hD (i : Fin 3) : 0 ≤ D i := mul_nonneg (pow_nonneg hR _) (hB i)
  have hpow (i j : Fin 3) : periodicDyadicCoefficientPower 0 univ (periodicDyadicGaussianIsometry (f i j)) ≤
      ENNReal.ofReal (B i ^ 2) := by
    rw [periodicDyadicCoefficientPower_zero_univ]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hf i j) _)
  have hweighted (i j : Fin 3) : Real.sqrt (∑ k ∈ S, (((2 : ℝ) ^ k) ^ periodicConvectionAnalysisWeight i *
      ‖periodicDyadicUnmaskedShellCoefficients k (f i j)‖) ^ 2) ≤ D i := by
    let p := periodicConvectionAnalysisWeight i
    let x (k : ℕ) := ‖periodicDyadicUnmaskedShellCoefficients k (f i j)‖
    have hbase : Real.sqrt (∑ k ∈ S, x k ^ 2) ≤ B i := by
      simpa only [x, pow_zero, one_mul] using sqrt_sum_periodicDyadicCoefficient_norm_sq_le 0 S (f i j) (B i) (hB i) (hpow i j)
    change Real.sqrt (∑ k ∈ S, (((2 : ℝ) ^ k) ^ p * x k) ^ 2) ≤ R ^ p * B i
    calc
      _ ≤ Real.sqrt ((R ^ p) ^ 2 * ∑ k ∈ S, x k ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have hkR : (2 : ℝ) ^ k ≤ R := pow_le_pow_right₀ (by norm_num) (hS k hk)
        have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ k) hkR p
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k) _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) 2
      _ = R ^ p * Real.sqrt (∑ k ∈ S, x k ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hR _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (pow_nonneg hR _)
  calc
    _ ≤ C * (D 0 * D 1 * D 2) := h (fun _ => S) f w hw D hD hweighted
    _ = _ := by
      simp only [D, periodicConvectionAnalysisWeight, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, if_false, if_true, pow_zero, one_mul]
      ring

/-- A fixed shell cutoff gives one bound on all selected convection work. -/
theorem norm_periodicDyadicConvectionAnalysisSum_le_of_bounded_shells (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
      (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k ∈ S, k ≤ N) → (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ∀ B : Fin 3 → ℝ, (∀ i, 0 ≤ B i) → (∀ i j, ‖f i j‖ ≤ B i) →
      ‖periodicDyadicConvectionAnalysisSum S f w‖ ≤ C * (B 0 * B 1 * B 2) := by
  obtain ⟨C, hC, h⟩ := norm_periodicDyadicConvectionAnalysisSum_le_of_bounded_shells_pow
  exact ⟨C * ((2 : ℝ) ^ N) ^ 4, by positivity, h N⟩

private theorem convectionAnalysisBox_split {S T : Finset ℕ} (hTS : T ⊆ S)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
    periodicDyadicConvectionAnalysisSum S f w - periodicDyadicConvectionAnalysisSum T f w =
      convectionAnalysisBox (S \ T) S S f w + convectionAnalysisBox T (S \ T) S f w +
        convectionAnalysisBox T T (S \ T) f w := by
  have hsplit (g : ℕ → ℂ) : ∑ k ∈ S, g k = (∑ k ∈ S \ T, g k) + ∑ k ∈ T, g k :=
    (Finset.sum_sdiff hTS).symm
  have h₀ : convectionAnalysisBox S S S f w =
      convectionAnalysisBox (S \ T) S S f w + convectionAnalysisBox T S S f w := by
    unfold periodicDyadicConvectionAnalysisBox
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hsplit _
  have h₁ : convectionAnalysisBox T S S f w =
      convectionAnalysisBox T (S \ T) S f w + convectionAnalysisBox T T S f w := by
    unfold periodicDyadicConvectionAnalysisBox
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => hsplit _
  have h₂ : convectionAnalysisBox T T S f w =
      convectionAnalysisBox T T (S \ T) f w + convectionAnalysisBox T T T f w := by
    unfold periodicDyadicConvectionAnalysisBox
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hsplit _
  change convectionAnalysisBox S S S f w - convectionAnalysisBox T T T f w = _
  rw [h₀, h₁, h₂]
  abel

set_option maxHeartbeats 800000 in
/-- A single dyadic cutoff controls all selected convection sums on a regular
    block whenever the coefficient-power bounds are uniform on that block.
    The selector can depend on the hull, including changes in its geometry. -/
theorem norm_sub_periodicDyadicConvectionAnalysisSum_cutoff_le :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) (N : ℕ) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
      (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ∀ B D : Fin 3 → ℝ, (∀ i, 0 ≤ B i) → (∀ i, 0 ≤ D i) →
      (∀ i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i) univ
        (periodicDyadicGaussianIsometry (f i j)) ≤ ENNReal.ofReal (B i ^ 2)) →
      (∀ i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i + 1) univ
        (periodicDyadicGaussianIsometry (f i j)) ≤ ENNReal.ofReal (D i ^ 2)) →
      ‖periodicDyadicConvectionAnalysisSum S f w -
        periodicDyadicConvectionAnalysisSum (S.filter fun k => k < N) f w‖ ≤
        C * (2 : ℝ)⁻¹ ^ N * (D 0 * B 1 * B 2 + B 0 * D 1 * B 2 + B 0 * B 1 * D 2) := by
  obtain ⟨C, hC, h⟩ := norm_convectionAnalysisBox_le
  refine ⟨C, hC, ?_⟩
  intro S N f w hw B D hB hD hbase hhigh
  let T := S.filter fun k => k < N
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have htail (k : ℕ) (hk : k ∈ S \ T) : N ≤ k := by
    obtain ⟨hks, hkt⟩ := Finset.mem_sdiff.mp hk
    exact le_of_not_gt fun h => hkt (Finset.mem_filter.mpr ⟨hks, h⟩)
  let q := (2 : ℝ)⁻¹ ^ N
  have hq : 0 ≤ q := by positivity
  let normOn (V : Finset ℕ) (i j : Fin 3) := Real.sqrt (∑ k ∈ V,
    (((2 : ℝ) ^ k) ^ periodicConvectionAnalysisWeight i * ‖periodicDyadicUnmaskedShellCoefficients k (f i j)‖) ^ 2)
  have hb (V : Finset ℕ) (i j : Fin 3) : normOn V i j ≤ B i :=
    sqrt_sum_periodicDyadicCoefficient_norm_sq_le _ _ _ (B i) (hB i) (hbase i j)
  have hd (i j : Fin 3) : normOn (S \ T) i j ≤ q * D i :=
    sqrt_shell_power_tail_le _ N _ htail _ (hD i) (hhigh i j)
  have h₀ : ‖convectionAnalysisBox (S \ T) S S f w‖ ≤ C * ((q * D 0) * B 1 * B 2) := by
    apply h ![S \ T, S, S] f w hw ![q * D 0, B 1, B 2]
    · intro i; fin_cases i
      · exact mul_nonneg hq (hD 0)
      · exact hB 1
      · exact hB 2
    · intro i j; fin_cases i
      · exact hd 0 j
      · exact hb S 1 j
      · exact hb S 2 j
  have h₁ : ‖convectionAnalysisBox T (S \ T) S f w‖ ≤ C * (B 0 * (q * D 1) * B 2) := by
    apply h ![T, S \ T, S] f w hw ![B 0, q * D 1, B 2]
    · intro i; fin_cases i
      · exact hB 0
      · exact mul_nonneg hq (hD 1)
      · exact hB 2
    · intro i j; fin_cases i
      · exact hb T 0 j
      · exact hd 1 j
      · exact hb S 2 j
  have h₂ : ‖convectionAnalysisBox T T (S \ T) f w‖ ≤ C * (B 0 * B 1 * (q * D 2)) := by
    apply h ![T, T, S \ T] f w hw ![B 0, B 1, q * D 2]
    · intro i; fin_cases i
      · exact hB 0
      · exact hB 1
      · exact mul_nonneg hq (hD 2)
    · intro i j; fin_cases i
      · exact hb T 0 j
      · exact hb T 1 j
      · exact hd 2 j
  change ‖periodicDyadicConvectionAnalysisSum S f w - periodicDyadicConvectionAnalysisSum T f w‖ ≤ _
  rw [convectionAnalysisBox_split hTS f w]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂)).trans_eq ?_
  dsimp only [q]
  ring

/-- Smoothness on a compact regular prefix supplies uniform weighted coefficient
    bounds on every finite Fourier truncation of the physical velocity. -/
theorem SolvesOn.uniform_coefficientPower_of_fourierSection {T b ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 b, ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      ∑ i : Fin 3, periodicDyadicCoefficientPower m univ (periodicDyadicGaussianIsometry
        (periodicSolenoidalSectionSignal E hE₀ (velocityFourierCoeff (fun x => u (x, t))) i)) ≤
      ENNReal.ofReal (B ^ 2) := by
  obtain ⟨B, hB, hmoment⟩ :=
    (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hb).uniform_moment m
  let C := (4 * Real.pi) ^ m
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨3 * (C * B), by positivity, ?_⟩
  intro t ht E hE₀
  let c := velocityFourierCoeff (fun x => u (x, t))
  let f := periodicSolenoidalSectionSignal E hE₀ c
  have hsol (n : WaveVector) : waveDot n (c n) = 0 :=
    velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ⟨ht.1, ht.2.trans_lt hb⟩) n
  have hfreq (n : WaveVector) : frequencyMagnitude n ^ m ≤ C * waveWeight m n := by
    have hs : Real.sqrt (waveLengthSq n) ≤ 2 * (1 + waveSize n) := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * (1 + waveSize n) by linarith [waveSize_nonneg n])]
      apply Real.sqrt_le_sqrt
      nlinarith [waveLengthSq_le_waveSize_sq n, waveSize_nonneg n, sq_nonneg (waveSize n)]
    have hmag : frequencyMagnitude n ≤ (4 * Real.pi) * (1 + waveSize n) := by
      unfold frequencyMagnitude
      linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * Real.pi by positivity)]
    unfold C waveWeight
    rw [← mul_pow]
    exact pow_le_pow_left₀ (frequencyMagnitude_nonneg n) hmag _
  let d (n : WaveVector) := waveWeight m n * ‖c n‖
  have hd (n : WaveVector) : 0 ≤ d n := mul_nonneg (waveWeight_nonneg _ _) (norm_nonneg _)
  have hsum : (∑ n ∈ E, C * d n) ≤ C * B := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (((hmoment t ht).1.sum_le_tsum E (fun n _ => hd n)).trans
      (hmoment t ht).2) hC
  have hpiece (i : Fin 3) : periodicDyadicCoefficientPower m univ (periodicDyadicGaussianIsometry (f i)) ≤
      ENNReal.ofReal ((C * B) ^ 2) := by
    refine (periodicDyadicCoefficientPower_univ_analysis_le_modes m (f i)).trans ?_
    have hcoeff (n : WaveVector) : UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n =
        if n ∈ E then c n i else 0 := by
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun n => lerayMode n (c n) i)) n = _
      rw [mFourierCoeff_periodicModeSynthesis, lerayMode_of_solenoidal (hsol n)]
    rw [tsum_eq_sum (s := E) (fun n hn => by simp [periodicModePower, hcoeff n, hn])]
    calc
      _ ≤ ∑ n ∈ E, ENNReal.ofReal ((C * B) * (C * d n)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hF := pow_nonneg (frequencyMagnitude_nonneg n) m
        rw [periodicModePower, hcoeff n, if_pos hn, ← ofReal_norm,
          ← ENNReal.ofReal_pow hF, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
        apply ENNReal.ofReal_le_ofReal
        have hx : frequencyMagnitude n ^ m * ‖c n i‖ ≤ C * d n := by
          exact (mul_le_mul (hfreq n) (norm_le_pi_norm (c n) i) (norm_nonneg _)
            (mul_nonneg hC (waveWeight_nonneg _ _))).trans_eq (by
            dsimp only [d]; ring)
        have hxB : C * d n ≤ C * B :=
          (Finset.single_le_sum (fun k _ => mul_nonneg hC (hd k)) hn).trans hsum
        rw [sq]
        exact mul_le_mul (hx.trans hxB) hx (mul_nonneg hF (norm_nonneg _)) (mul_nonneg hC hB)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (mul_nonneg hC hB) (mul_nonneg hC (hd n))),
          ← Finset.mul_sum, sq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hB))
  calc
    _ ≤ ∑ _ : Fin 3, ENNReal.ofReal ((C * B) ^ 2) := Finset.sum_le_sum fun i _ => hpiece i
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg (C * B))]
      apply ENNReal.ofReal_le_ofReal
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      nlinarith [sq_nonneg (C * B)]

/-- On a compact regular prefix the original and both localized fields have
    uniform coefficient bounds, even when the cutoff and mask vary. -/
theorem SolvesOn.uniform_coefficientPower_of_lerayLocalizedSections {T b ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 b, ∀ (K : Finset ℤ) (D E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      D ⊆ E → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) →
      ∀ (a : PeriodicFramePhase → ℝ) (ha : Measurable a), (∀ z, 0 ≤ a z) → ∀ ha₁ : ∀ z, |a z| ≤ 1,
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      let c (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
      let f := periodicSolenoidalSectionSignal E hE₀ c
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
      let V := periodicDyadicGaussianIsometry
      ∀ i : Fin 3,
        periodicDyadicCoefficientPower m univ (V (f i)) ≤ ENNReal.ofReal (B ^ 2) ∧
        periodicDyadicCoefficientPower m univ (V (v i)) ≤ ENNReal.ofReal (B ^ 2) ∧
        periodicDyadicCoefficientPower m univ (V (f i - v i)) ≤ ENNReal.ofReal (B ^ 2) := by
  obtain ⟨M, hM, hSource⟩ := hu.uniform_coefficientPower_of_fourierSection hb m
  obtain ⟨C₀, hC₀, C, hC, hMask⟩ := periodicDyadicCoefficientPower_lerayLocalized_regions_le 0
  let A := (2 : ℝ) ^ m * (C₀ + C)
  have hA : 0 ≤ A := by positivity
  let B := (1 + 3 * A) * M
  have hB : 0 ≤ B := by positivity
  refine ⟨B, hB, ?_⟩
  intro t ht K D E hE₀ hDE hE hcover a ha ha₀ ha₁ haK c f v V i
  have hd₀ : (0 : WaveVector) ∉ D := fun h => hE₀ (hDE h)
  let d := velocityFourierCoeff (fun x => u (x, t))
  have hc (n : WaveVector) (hn : n ∉ D) : c n = 0 := if_neg hn
  have hsol (n : WaveVector) : waveDot n (c n) = 0 := by
    dsimp only [c]
    split_ifs
    · exact velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ⟨ht.1, ht.2.trans_lt hb⟩) n
    · simp [waveDot]
  have hsource (j : Fin 3) : f j = periodicSolenoidalSectionSignal D hd₀ d j := by
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => lerayMode n (c n) j) = periodicModeSynthesis D (fun n => lerayMode n (d n) j)
    unfold periodicModeSynthesis
    rw [← Finset.sum_subset hDE (fun n _ hn => by simp [hc n hn])]
    exact Finset.sum_congr rfl fun n hn => by simp only [c, if_pos hn, d]
  let P := ∑ j : Fin 3, periodicDyadicCoefficientPower m univ (V (f j))
  have hP : P ≤ ENNReal.ofReal (M ^ 2) := by
    dsimp only [P, V]
    simp_rw [hsource]
    exact hSource t ht D hd₀
  have h := hMask m K E D hE₀ hDE hE hcover univ univ MeasurableSet.univ MeasurableSet.univ
    (L := 1) (δIn := 1) (δOut := 1) (by norm_num) zero_le_one zero_le_one a ha ha₀ ha₁ haK
    (fun _ _ w _ _ _ _ => sub_le_self 1 (ha₀ w)) (fun _ _ w _ _ _ => (le_abs_self _).trans (ha₁ w)) c hc hsol i
  have hboth : periodicDyadicCoefficientPower m univ (V (f i - v i)) ≤ 3 * ENNReal.ofReal (A ^ 2) * P ∧
      periodicDyadicCoefficientPower m univ (V (v i)) ≤ 3 * ENNReal.ofReal (A ^ 2) * P := by
    rw [ENNReal.ofReal_pow hA]
    simpa only [A, P, V, f, v, pow_zero, div_one, mul_one] using h
  have hsource_le : ENNReal.ofReal (M ^ 2) ≤ ENNReal.ofReal (B ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hM (le_mul_of_one_le_left hM (by linarith only [hA])) _)
  have hprojected : 3 * ENNReal.ofReal (A ^ 2) * P ≤ ENNReal.ofReal (B ^ 2) := by
    refine (mul_le_mul_right hP _).trans ?_
    rw [← (show ENNReal.ofReal (3 : ℝ) = 3 by norm_num), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg A))]
    apply ENNReal.ofReal_le_ofReal
    have hscaled : 3 * (A ^ 2 * M ^ 2) ≤ (3 * A * M) ^ 2 := by nlinarith [sq_nonneg (A * M)]
    have hlarge : 3 * A * M ≤ B := by dsimp only [B]; nlinarith
    calc
      _ = 3 * (A ^ 2 * M ^ 2) := by ring
      _ ≤ _ := hscaled.trans (pow_le_pow_left₀ (by positivity) hlarge _)
  exact ⟨(Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans (hP.trans hsource_le),
    hboth.2.trans hprojected, hboth.1.trans hprojected⟩

/-- One cutoff controls both mixed convection forms on the whole compact
    regular prefix, for all padded Fourier sections and all admissible masks.
    In particular it can be chosen before the finite hull and its selectors. -/
theorem SolvesOn.exists_uniform_mixedConvectionCutoff {T b ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t ∈ Icc 0 b, ∀ (K : Finset ℤ) (D E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      D ⊆ E → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) →
      ∀ (a : PeriodicFramePhase → ℝ) (ha : Measurable a), (∀ z, 0 ≤ a z) → ∀ ha₁ : ∀ z, |a z| ≤ 1,
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      let c (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
      let f := periodicSolenoidalSectionSignal E hE₀ c
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
      let g₁ : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![f - v, f, v]
      let g₂ : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![v, f - v, v]
      ∀ (S : Finset ℕ) (w₁ w₂ : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ a b c z, ‖w₁ a b c z‖ ≤ 1) → (∀ a b c z, ‖w₂ a b c z‖ ≤ 1) →
      let work (S' : Finset ℕ) := periodicDyadicConvectionAnalysisSum S' g₁ w₁ +
        periodicDyadicConvectionAnalysisSum S' g₂ w₂
      ‖work S - work (S.filter fun k => k < N)‖ < ε := by
  choose M hM hPower using fun m => hu.uniform_coefficientPower_of_lerayLocalizedSections hb m
  obtain ⟨C, _, hcut⟩ := norm_sub_periodicDyadicConvectionAnalysisSum_cutoff_le
  let B (i : Fin 3) := M (periodicConvectionAnalysisWeight i)
  let A (i : Fin 3) := M (periodicConvectionAnalysisWeight i + 1)
  let total := A 0 * B 1 * B 2 + B 0 * A 1 * B 2 + B 0 * B 1 * A 2
  have hgeom : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun N : ℕ => 2 * (C * (2 : ℝ)⁻¹ ^ N * total)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := C)).mul hgeom |>.mul
      (tendsto_const_nhds (x := total))))
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hlim).2 ε hε).exists
  refine ⟨N, ?_⟩
  intro t ht K D E hE₀ hDE hE hcover a ha ha₀ ha₁ haK c f v g₁ g₂ S w₁ w₂ hw₁ hw₂ work
  let V := periodicDyadicGaussianIsometry
  have hp (m : ℕ) (j : Fin 3) := hPower m t ht K D E hE₀ hDE hE hcover a ha ha₀ ha₁ haK j
  have hG₁ (q : ℕ) (i j : Fin 3) : periodicDyadicCoefficientPower q univ (V (g₁ i j)) ≤ ENNReal.ofReal (M q ^ 2) := by
    fin_cases i
    · exact (hp q j).2.2
    · exact (hp q j).1
    · exact (hp q j).2.1
  have hG₂ (q : ℕ) (i j : Fin 3) : periodicDyadicCoefficientPower q univ (V (g₂ i j)) ≤ ENNReal.ofReal (M q ^ 2) := by
    fin_cases i
    · exact (hp q j).2.1
    · exact (hp q j).2.2
    · exact (hp q j).2.1
  have h₁ := hcut S N g₁ w₁ hw₁ B A (fun _ => hM _) (fun _ => hM _) (fun i j => hG₁ _ i j) (fun i j => hG₁ _ i j)
  have h₂ := hcut S N g₂ w₂ hw₂ B A (fun _ => hM _) (fun _ => hM _) (fun i j => hG₂ _ i j) (fun i j => hG₂ _ i j)
  let S' := S.filter fun k => k < N
  have heq : work S - work S' =
      (periodicDyadicConvectionAnalysisSum S g₁ w₁ - periodicDyadicConvectionAnalysisSum S' g₁ w₁) +
      (periodicDyadicConvectionAnalysisSum S g₂ w₂ - periodicDyadicConvectionAnalysisSum S' g₂ w₂) := by
    dsimp only [work]
    abel
  rw [heq]
  refine ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_lt ?_
  calc
    _ = 2 * (C * (2 : ℝ)⁻¹ ^ N * total) := by
      change C * (2 : ℝ)⁻¹ ^ N * total + C * (2 : ℝ)⁻¹ ^ N * total = 2 * (C * (2 : ℝ)⁻¹ ^ N * total)
      ring
    _ < ε := hN

set_option maxHeartbeats 800000 in
/-- A localized output mode only uses input from active bands containing
    that output. Disjoint active bands contribute zero in its synthesis. -/
theorem periodicDyadicLerayLocalizedModes_eq_at_of_band_agreement (K : Finset ℤ)
    (E₁ E₂ : Finset WaveVector) (h₁ : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E₁)
    (h₂ : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E₂) (h₁₀ : (0 : WaveVector) ∉ E₁)
    (h₂₀ : (0 : WaveVector) ∉ E₂) (a : PeriodicFramePhase → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (c₁ c₂ : WaveVector → ComplexVelocity) (n : WaveVector)
    (hc : ∀ k ∈ K, n ∈ periodicDyadicBandModes k → ∀ m ∈ periodicDyadicBandModes k, c₁ m = c₂ m) :
    periodicDyadicLerayLocalizedModes E₁ a ha ha₁ c₁ n = periodicDyadicLerayLocalizedModes E₂ a ha ha₁ c₂ n := by
  rw [periodicDyadicLerayLocalizedModes_eq_sum_shellSynthesis K E₁ h₁₀ h₁ a ha ha₁ haK c₁ n,
    periodicDyadicLerayLocalizedModes_eq_sum_shellSynthesis K E₂ h₂₀ h₂ a ha ha₁ haK c₂ n]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  by_cases hn : n ∈ periodicDyadicBandModes k
  · let f₁ := periodicSolenoidalSectionSignal E₁ h₁₀ c₁ i
    let f₂ := periodicSolenoidalSectionSignal E₂ h₂₀ c₂ i
    have hb : periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) f₁ =
        periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) f₂ := by
      unfold periodicFourierBand periodicModeSynthesis
      apply Finset.sum_congr rfl
      intro m hm
      have he₁ : UnitAddTorus.mFourierCoeff (f₁ : PeriodicSignalL2) m = lerayMode m (c₁ m) i :=
        (mFourierCoeff_periodicModeSynthesis E₁ _ m).trans (if_pos (h₁ k hk hm))
      have he₂ : UnitAddTorus.mFourierCoeff (f₂ : PeriodicSignalL2) m = lerayMode m (c₂ m) i :=
        (mFourierCoeff_periodicModeSynthesis E₂ _ m).trans (if_pos (h₂ k hk hm))
      dsimp only
      rw [he₁, he₂, hc k hk hn m hm]
    change periodicDyadicShellSolenoidalModes k (periodicDyadicMaskedShellCoefficients a ha ha₁ k f₁) _ n =
      periodicDyadicShellSolenoidalModes k (periodicDyadicMaskedShellCoefficients a ha ha₁ k f₂) _ n
    simp only [periodicDyadicMaskedShellCoefficients, hb]
  · simp only [periodicDyadicShellSolenoidalModes_eq_zero_of_notMem k _ _ hn]

/-- A fixed mask only uses input modes in its active dyadic bands. Once
    those modes are included in a Fourier section, enlarging the section
    leaves the entire localized velocity unchanged. -/
theorem periodicDyadicLerayLocalizedModes_eq_of_active_agreement (K : Finset ℤ)
    (E₁ E₂ : Finset WaveVector) (h₁ : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E₁)
    (h₂ : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E₂) (h₁₀ : (0 : WaveVector) ∉ E₁)
    (h₂₀ : (0 : WaveVector) ∉ E₂) (a : PeriodicFramePhase → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (c₁ c₂ : WaveVector → ComplexVelocity) (hc : ∀ k ∈ K, ∀ n ∈ periodicDyadicBandModes k, c₁ n = c₂ n) :
    periodicDyadicLerayLocalizedModes E₁ a ha ha₁ c₁ = periodicDyadicLerayLocalizedModes E₂ a ha ha₁ c₂ := by
  funext n
  exact periodicDyadicLerayLocalizedModes_eq_at_of_band_agreement K E₁ E₂ h₁ h₂ h₁₀ h₂₀ a ha ha₁ haK c₁ c₂ n
    (fun k hk _ => hc k hk)

/-- The physical projected convection is the uniform limit on a compact
    regular prefix of the projected convection of Fourier sections, at each
    fixed output mode. -/
theorem SolvesOn.tendstoUniformlyOn_projectedConvection_waveBox {T b ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T) (k : WaveVector) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let cut (N : ℕ) (t : ℝ) (n : WaveVector) := if n ∈ waveBox N then c t n else 0
    TendstoUniformlyOn (fun N t => fullProjectedConvection (cut N t) (cut N t) k)
      (fun t => fullProjectedConvection (c t) (c t) k) atTop (Icc 0 b) := by
  intro c cut
  obtain ⟨M, hM, hmass⟩ :=
    (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hb).uniform_mass
  have hmass' (t : Icc (0 : ℝ) b) : Summable (fun n => ‖c t n‖) ∧ fourierMass (c t) ≤ M := hmass t t.2
  have hcut (N : ℕ) (t : Icc (0 : ℝ) b) : Summable (fun n => ‖cut N t n‖) ∧ fourierMass (cut N t) ≤ M := by
    have hle (n : WaveVector) : ‖cut N t n‖ ≤ ‖c t n‖ := by
      dsimp only [cut]
      split_ifs <;> simp
    have hsum := (hmass' t).1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact ⟨hsum, (hsum.tsum_le_tsum hle (hmass' t).1).trans (hmass' t).2⟩
  have hconv (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N in atTop, ∀ t : Icc (0 : ℝ) b, fourierMass (cut N t - c t) < ε := by
    filter_upwards [hu.eventually_small_weighted_waveBox_tail hb 0 hε] with N hN t
    have hEq : fourierMass (cut N t - c t) = ∑' n : {n // n ∉ waveBox N}, ‖c t n‖ := by
      let U : Set WaveVector := {n | n ∉ waveBox N}
      refine (tsum_congr ?_).trans (tsum_subtype U (fun n => ‖c t n‖)).symm
      intro n
      by_cases hn : n ∈ waveBox N <;> simp [cut, U, hn]
    rw [hEq]
    simpa only [waveWeight, pow_zero, one_mul] using hN t t.2
  have h := tendstoUniformly_fullProjectedConvection hM hcut hmass' hconv k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp h) ε hε] with N hN t ht
  exact hN ⟨t, ht⟩

private theorem periodicConvectionWork_eq_pairing (E : Finset WaveVector) (a b v : WaveVector → ComplexVelocity) :
    periodicConvectionWork E a b v = ∑ n ∈ E, ∑ i : Fin 3,
      (starRingEnd ℂ) (v n i) * fullProjectedConvection a b n i := by
  unfold periodicConvectionWork
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪∑ n ∈ E, v n i • UnitAddTorus.mFourierBasis n,
    periodicModeSynthesis E (fun n => fullProjectedConvection a b n i)⟫_ℂ = _
  simp only [sum_inner, inner_smul_left, ← mFourierCoeff_eq_inner_basis]
  exact Finset.sum_congr rfl fun n hn => by rw [mFourierCoeff_periodicModeSynthesis, if_pos hn]

/-- A fixed finite output section gives uniform convergence of the actual
    convection pairing, including with a time-dependent bounded test field. -/
theorem SolvesOn.tendstoUniformlyOn_convectionWork_waveBox {T b ν M : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T)
    (E : Finset WaveVector) (v : ℝ → WaveVector → ComplexVelocity) (hM : 0 ≤ M)
    (hv : ∀ t ∈ Icc 0 b, ∀ n ∈ E, ‖v t n‖ ≤ M) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let cut (N : ℕ) (t : ℝ) (n : WaveVector) := if n ∈ waveBox N then c t n else 0
    TendstoUniformlyOn (fun N t => periodicConvectionWork E (cut N t) (cut N t) (v t))
      (fun t => periodicConvectionWork E (c t) (c t) (v t)) atTop (Icc 0 b) := by
  intro c cut
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let C := (E.card : ℝ) * (3 * M)
  let δ := ε / (C + 1)
  have hC : 0 ≤ C := by positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall : ∀ᶠ N in atTop, ∀ n ∈ E, ∀ t ∈ Icc 0 b,
      ‖fullProjectedConvection (c t) (c t) n - fullProjectedConvection (cut N t) (cut N t) n‖ < δ :=
    (eventually_all_finset E).mpr fun n _ => by
      simpa only [dist_eq_norm] using
        (Metric.tendstoUniformlyOn_iff.mp (hu.tendstoUniformlyOn_projectedConvection_waveBox hb n)) δ hδ
  filter_upwards [hsmall] with N hN t ht
  rw [dist_eq_norm, periodicConvectionWork_eq_pairing, periodicConvectionWork_eq_pairing, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ E, ∑ _ : Fin 3, M * δ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_sub, norm_mul, Complex.norm_conj]
      exact mul_le_mul ((norm_le_pi_norm (v t n) i).trans (hv t ht n hn))
        ((norm_le_pi_norm _ i).trans (hN n hn t ht).le) (norm_nonneg _) hM
    _ = C * δ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]; norm_num; ring
    _ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := by dsimp only [δ]; field_simp

end NavierStokes
