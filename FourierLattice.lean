import FourierCrossing
import ShellConvection
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Inverse-frequency sums on the three-dimensional lattice

A cubic shell has quadratically many modes. On that shell the squared
inverse frequency is bounded by the reciprocal square of its radius,
so each shell contributes a uniform constant.
-/

open Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokes

private theorem frequencyMagnitude_zero : frequencyMagnitude 0 = 0 := by
  simp [frequencyMagnitude, waveLengthSq]

theorem sum_inv_frequency_sq_waveBox_le (N : ℕ) :
    (∑ k ∈ waveBox N, (frequencyMagnitude k ^ 2)⁻¹) ≤
      (26 / (2 * Real.pi) ^ 2) * (N : ℝ) := by
  classical
  induction N with
  | zero =>
    have hbox : waveBox 0 = {0} := by
      ext k
      rw [mem_waveBox, Finset.mem_singleton]
      constructor
      · intro h
        funext i
        have hi : (k i : ℝ) = 0 := abs_eq_zero.mp (le_antisymm (by simpa using h i) (abs_nonneg _))
        exact_mod_cast hi
      · intro h
        subst k
        simp
    simp [hbox, frequencyMagnitude_zero]
  | succ n ih =>
    have hsub : waveBox n ⊆ waveBox (n + 1) := fun k hk => mem_waveBox.mpr fun i =>
      ((mem_waveBox.mp hk) i).trans (by norm_num)
    let D := waveBox (n + 1) \ waveBox n
    have hcard₀ := Finset.card_sdiff_add_card_eq_card hsub
    change D.card + (waveBox n).card = (waveBox (n + 1)).card at hcard₀
    rw [waveBox_card_eq, waveBox_card_eq] at hcard₀
    have hcard₁ : (D.card : ℝ) + (2 * (n : ℝ) + 1) ^ 3 =
        (2 * ((n : ℝ) + 1) + 1) ^ 3 := by exact_mod_cast hcard₀
    have hcard : (D.card : ℝ) ≤ 26 * ((n : ℝ) + 1) ^ 2 := by
      nlinarith only [hcard₁, sq_nonneg (n : ℝ), show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
    let A := (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2
    have hA : 0 < A := by dsimp [A]; positivity
    have hterm (k : WaveVector) (hk : k ∈ D) : (frequencyMagnitude k ^ 2)⁻¹ ≤ A⁻¹ := by
      have hn : ¬ ∀ i : Fin 3, |(k i : ℝ)| ≤ (n : ℝ) :=
        fun h => (Finset.mem_sdiff.mp hk).2 (mem_waveBox.mpr h)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hiZ : (n : ℤ) < |k i| := by exact_mod_cast (lt_of_not_ge hi)
      have hiR : (n : ℝ) + 1 ≤ |(k i : ℝ)| := by
        exact_mod_cast (show (n : ℤ) + 1 ≤ |k i| by omega)
      have hfreq : (2 * Real.pi) * ((n : ℝ) + 1) ≤ frequencyMagnitude k :=
        mul_le_mul_of_nonneg_left (hiR.trans (wave_coordinate_le k i)) (by positivity)
      have hsq : A ≤ frequencyMagnitude k ^ 2 := by
        rw [show A = ((2 * Real.pi) * ((n : ℝ) + 1)) ^ 2 from (mul_pow _ _ _).symm]
        exact pow_le_pow_left₀ (by positivity) hfreq 2
      exact (inv_le_inv₀ (hA.trans_le hsq) hA).mpr hsq
    have hshell : (∑ k ∈ D, (frequencyMagnitude k ^ 2)⁻¹) ≤ 26 / (2 * Real.pi) ^ 2 := calc
      _ ≤ ∑ _k ∈ D, A⁻¹ := Finset.sum_le_sum hterm
      _ = (D.card : ℝ) * A⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ (26 * ((n : ℝ) + 1) ^ 2) * A⁻¹ := mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hA.le)
      _ = _ := by
        dsimp only [A]
        field_simp [Real.pi_pos.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
    calc
      _ = (∑ k ∈ D, (frequencyMagnitude k ^ 2)⁻¹) +
          ∑ k ∈ waveBox n, (frequencyMagnitude k ^ 2)⁻¹ := (Finset.sum_sdiff hsub).symm
      _ ≤ 26 / (2 * Real.pi) ^ 2 + (26 / (2 * Real.pi) ^ 2) * (n : ℝ) := add_le_add hshell ih
      _ = _ := by push_cast; ring

/-- For mean-zero data, the absolute low-input mass is bounded by the
    gradient energy and the number of cubic shells below the cutoff. -/
theorem lowInput_fourierMass_sq_le_gradient {w : Space → Space}
    (hw : ContDiff ℝ ∞ w) (hper : PeriodicField w) (hz : velocityFourierCoeff w 0 = 0)
    (R : ℝ) (a : Space) :
    fourierMass (lowInputModes R (velocityFourierCoeff w)) ^ 2 ≤
      ((26 / (2 * Real.pi) ^ 2) * (⌈R / (2 * Real.pi)⌉₊ : ℝ)) * cellIntegral a (gradientSquared w) := by
  classical
  let c := velocityFourierCoeff w
  let b := lowInputModes R c
  let N := ⌈R / (2 * Real.pi)⌉₊
  let E := cellIntegral a (gradientSquared w)
  let C := (26 / (2 * Real.pi) ^ 2) * (N : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := integral_nonneg (gradientSquared_nonneg w)
  have hsupport (k : WaveVector) (hk : k ∉ waveBox N) : ‖b k‖ = 0 := by
    have hfreq : ¬ frequencyMagnitude k ≤ R := by
      intro h
      have hω : Real.sqrt (waveLengthSq k) ≤ R / (2 * Real.pi) := by
        apply (le_div_iff₀ (show 0 < 2 * Real.pi by positivity)).mpr
        simpa only [frequencyMagnitude, mul_comm (2 * Real.pi)] using h
      exact hk (mem_waveBox.mpr fun i => (wave_coordinate_le k i).trans (hω.trans (Nat.le_ceil _)))
    simp [b, lowInputModes, hfreq]
  have hsum : fourierMass b = ∑ k ∈ waveBox N, ‖b k‖ := tsum_eq_sum hsupport
  have hterm (k : WaveVector) : ‖b k‖ ≤ (frequencyMagnitude k)⁻¹ * (frequencyMagnitude k * ‖c k‖) := by
    by_cases hk : k = 0
    · simp [hk, b, c, hz, lowInputModes]
    · have hpos : 0 < frequencyMagnitude k :=
        mul_pos (by positivity) (Real.sqrt_pos.2 (waveLengthSq_pos hk))
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      dsimp only [b, lowInputModes]
      split <;> simp
  obtain ⟨hg, hgrad⟩ := modeGradientPower_of_velocity hw hper a
  have hgrad' : (∑ k ∈ waveBox N, (frequencyMagnitude k * ‖c k‖) ^ 2) ≤ E :=
    (hg.sum_le_tsum _ (fun k _ => sq_nonneg _)).trans hgrad
  have hbound : fourierMass b ≤ Real.sqrt C * Real.sqrt E := calc
    _ = ∑ k ∈ waveBox N, ‖b k‖ := hsum
    _ ≤ ∑ k ∈ waveBox N, (frequencyMagnitude k)⁻¹ * (frequencyMagnitude k * ‖c k‖) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ ≤ Real.sqrt (∑ k ∈ waveBox N, (frequencyMagnitude k ^ 2)⁻¹) *
          Real.sqrt (∑ k ∈ waveBox N, (frequencyMagnitude k * ‖c k‖) ^ 2) := by
      simpa only [inv_pow] using Real.sum_mul_le_sqrt_mul_sqrt (waveBox N)
        (fun k => (frequencyMagnitude k)⁻¹) (fun k => frequencyMagnitude k * ‖c k‖)
    _ ≤ Real.sqrt C * Real.sqrt E := mul_le_mul (Real.sqrt_le_sqrt (sum_inv_frequency_sq_waveBox_le N))
      (Real.sqrt_le_sqrt hgrad') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ (Real.sqrt C * Real.sqrt E) ^ 2 := pow_le_pow_left₀ (fourierMass_nonneg _) hbound 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hE]

/-- The inverse-square mass in a frequency ball grows at most linearly in
    its radius. The zero frequency has weight zero. -/
theorem sum_inv_frequency_sq_le_of_radius (S : Finset WaveVector) {R : ℝ} (hR : 1 ≤ R)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ R) :
    (∑ k ∈ S, (frequencyMagnitude k ^ 2)⁻¹) ≤ 2 * R := by
  let N := ⌈R / (2 * Real.pi)⌉₊
  have hp : 0 < 2 * Real.pi := by positivity
  have hR' : 0 ≤ R := zero_le_one.trans hR
  have hbound : (N : ℝ) ≤ 2 * R := by
    refine (Nat.ceil_lt_add_one (div_nonneg hR' hp.le)).le.trans ?_
    have hdiv : R / (2 * Real.pi) ≤ R := div_le_self hR' (by linarith [Real.pi_gt_three])
    linarith only [hdiv, hR]
  have hbox : S ⊆ waveBox N := by
    intro k hk
    refine mem_waveBox.mpr fun i => (wave_coordinate_le k i).trans ?_
    have hroot : Real.sqrt (waveLengthSq k) ≤ R / (2 * Real.pi) :=
      (le_div_iff₀ hp).mpr (by simpa only [frequencyMagnitude, mul_comm (2 * Real.pi)] using hS k hk)
    exact hroot.trans (Nat.le_ceil _)
  have hcoef : 26 / (2 * Real.pi) ^ 2 ≤ 1 := by
    apply (div_le_one₀ (sq_pos_of_pos hp)).mpr
    exact (by norm_num : (26 : ℝ) ≤ 6 ^ 2).trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 2)
  calc
    _ ≤ ∑ k ∈ waveBox N, (frequencyMagnitude k ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hbox (fun k _ _ => inv_nonneg.mpr (sq_nonneg _))
    _ ≤ (26 / (2 * Real.pi) ^ 2) * (N : ℝ) := sum_inv_frequency_sq_waveBox_le N
    _ ≤ (N : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hcoef
    _ ≤ _ := hbound

private noncomputable def radialInverseFrequencyProduct (R : ℝ) (k : WaveVector) : ℝ :=
  (frequencyMagnitude k ^ 2)⁻¹ / (max (frequencyMagnitude k) R) ^ 2

set_option maxHeartbeats 950000 in
private theorem sum_radialInverseFrequencyProduct_le (S : Finset WaveVector) {R : ℝ} (hR : 1 ≤ R) :
    (∑ k ∈ S, radialInverseFrequencyProduct R k) ≤ 10 / R := by
  classical
  let b (j : ℕ) := (2 : ℝ) ^ j * R
  let A (j : ℕ) := S.filter fun k => frequencyMagnitude k ≤ b j
  let w (k : WaveVector) := (frequencyMagnitude k ^ 2)⁻¹
  let F (k : WaveVector) := radialInverseFrequencyProduct R k
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hb₀ : b 0 = R := by simp [b]
  have hb (j : ℕ) : 0 < b j := mul_pos (by positivity) hR'
  have hbstep (j : ℕ) : b (j + 1) = 2 * b j := by simp only [b, pow_succ]; ring
  have hbOne (j : ℕ) : 1 ≤ b j :=
    le_trans hR (le_mul_of_one_le_left hR'.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hw (k : WaveVector) : 0 ≤ w k := inv_nonneg.mpr (sq_nonneg _)
  have hmemb (j : ℕ) (k : WaveVector) (hk : k ∈ A j) : frequencyMagnitude k ≤ b j := (Finset.mem_filter.mp hk).2
  have hmass (j : ℕ) : (∑ k ∈ A j, w k) ≤ 2 * b j := sum_inv_frequency_sq_le_of_radius _ (hbOne j) (hmemb j)
  have hbase : (∑ k ∈ A 0, F k) ≤ 2 / R := by
    calc
      _ = (∑ k ∈ A 0, w k) / R ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : frequencyMagnitude k ≤ R := (hmemb 0 k hk).trans_eq hb₀
        change w k / (max (frequencyMagnitude k) R) ^ 2 = w k / R ^ 2
        rw [max_eq_right hk']
      _ ≤ (2 * R) / R ^ 2 := div_le_div_of_nonneg_right ((hmass 0).trans_eq (by rw [hb₀])) (sq_nonneg _)
      _ = _ := by field_simp [hR'.ne']
  have htail (j : ℕ) : (∑ k ∈ A (j + 1) \ A j, F k) ≤ 4 / b j := by
    let D := A (j + 1) \ A j
    have hlarge (k : WaveVector) (hk : k ∈ D) : b j < frequencyMagnitude k := by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_sdiff.mp hk
      exact lt_of_not_ge fun h => hk₂ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk₁).1, h⟩)
    calc
      _ ≤ (∑ k ∈ D, w k) / (b j) ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_le_sum
        intro k hk
        exact div_le_div_of_nonneg_left (hw k) (sq_pos_of_pos (hb j))
          (pow_le_pow_left₀ (hb j).le ((hlarge k hk).le.trans (le_max_left _ _)) 2)
      _ ≤ (2 * b (j + 1)) / (b j) ^ 2 := div_le_div_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun k _ _ => hw k)).trans (hmass (j + 1)))
        (sq_nonneg _)
      _ = _ := by
        rw [hbstep]
        field_simp [(hb j).ne']
        norm_num
  have hsum (j : ℕ) : (∑ k ∈ A j, F k) ≤ 10 / R - 8 / b j := by
    induction j with
    | zero => rw [hb₀]; exact hbase.trans_eq (by ring)
    | succ j ih =>
      have hsub : A j ⊆ A (j + 1) := fun k hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
        (hmemb j k hk).trans (by rw [hbstep]; linarith only [(hb j).le])⟩
      calc
        _ = (∑ k ∈ A (j + 1) \ A j, F k) + ∑ k ∈ A j, F k := (Finset.sum_sdiff hsub).symm
        _ ≤ 4 / b j + (10 / R - 8 / b j) := add_le_add (htail j) ih
        _ = _ := by
          rw [hbstep]
          field_simp [hR'.ne', (hb j).ne']
          ring
  let M := ∑ k ∈ S, frequencyMagnitude k
  obtain ⟨j, hj⟩ := ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))) (M / R)).exists
  have hcover : A j = S := Finset.filter_true_of_mem fun k hk =>
    (Finset.single_le_sum (fun n _ => frequencyMagnitude_nonneg n) hk).trans ((div_le_iff₀ hR').mp hj)
  rw [← hcover]
  exact (hsum j).trans (sub_le_self _ (div_nonneg (by norm_num) (hb j).le))

/-- When one input of every pair lies above radius `R`, the inverse
    squared frequency convolution is bounded by `20 / R` at every output. -/
theorem sum_inv_frequency_sq_convolution_le_of_large_input (S : Finset WaveVector)
    (k : WaveVector) {R : ℝ} (hR : 1 ≤ R)
    (hS : ∀ m ∈ S, R ≤ max (frequencyMagnitude m) (frequencyMagnitude (k - m))) :
    (∑ m ∈ S, (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹) ≤ 20 / R := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let W := radialInverseFrequencyProduct R
  have hW (m : WaveVector) : 0 ≤ W m := div_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
  have hpair (m n : WaveVector) (hn : R ≤ frequencyMagnitude n) (h : frequencyMagnitude m ≤ frequencyMagnitude n) :
      (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude n ^ 2)⁻¹ ≤ W m := by
    have hmax : max (frequencyMagnitude m) R ≤ frequencyMagnitude n := max_le h hn
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (inv_nonneg.mpr (sq_nonneg _))
      (sq_pos_of_pos (hR'.trans_le (le_max_right _ _))) (pow_le_pow_left₀ (le_max_of_le_right hR'.le) hmax 2)
  have hterm (m : WaveVector) (hm : m ∈ S) :
      (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹ ≤
      W m + W (k - m) := by
    rcases le_total (frequencyMagnitude m) (frequencyMagnitude (k - m)) with h | h
    · exact (hpair m (k - m) ((max_eq_right h) ▸ hS m hm) h).trans (le_add_of_nonneg_right (hW _))
    · rw [mul_comm]
      exact (hpair (k - m) m ((max_eq_left h) ▸ hS m hm) h).trans (le_add_of_nonneg_left (hW _))
  let e := (Equiv.subLeft k).toEmbedding
  calc
    _ ≤ ∑ m ∈ S, (W m + W (k - m)) := Finset.sum_le_sum hterm
    _ = (∑ m ∈ S, W m) + ∑ m ∈ S.map e, W m := by
      rw [Finset.sum_add_distrib, Finset.sum_map]
      rfl
    _ ≤ 10 / R + 10 / R := add_le_add (sum_radialInverseFrequencyProduct_le S hR)
      (sum_radialInverseFrequencyProduct_le _ hR)
    _ = _ := by ring

/-- On any finite set of input modes, the convolution of the two inverse
    squared frequencies is bounded by the inverse output frequency. -/
theorem sum_inv_frequency_sq_convolution_le (S : Finset WaveVector) {k : WaveVector} (hk : k ≠ 0) :
    (∑ m ∈ S, (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹) ≤
      40 / frequencyMagnitude k := by
  have hcoord : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have hi₁ : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hω : 2 * Real.pi ≤ frequencyMagnitude k :=
    (mul_one (2 * Real.pi)).symm.trans_le
      (mul_le_mul_of_nonneg_left (hi₁.trans (wave_coordinate_le k i)) (by positivity))
  have hR : 1 ≤ frequencyMagnitude k / 2 := by linarith [Real.pi_gt_three]
  have hS (m : WaveVector) (_ : m ∈ S) :
      frequencyMagnitude k / 2 ≤ max (frequencyMagnitude m) (frequencyMagnitude (k - m)) := by
    have htri := frequencyMagnitude_add_le m (k - m)
    rw [show m + (k - m) = k by abel] at htri
    linarith only [htri, le_max_left (frequencyMagnitude m) (frequencyMagnitude (k - m)),
      le_max_right (frequencyMagnitude m) (frequencyMagnitude (k - m))]
  exact (sum_inv_frequency_sq_convolution_le_of_large_input S k hR hS).trans_eq (by ring)

/-- The two inverse-square lattice weights have a summable convolution at
    each nonzero output, with a bound uniform in the output mode. -/
theorem inv_frequency_sq_convolution_le {k : WaveVector} (hk : k ≠ 0) :
    Summable (fun m => (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹) ∧
    (∑' m, (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹) ≤ 40 / frequencyMagnitude k := by
  have h := summable_of_sum_le (fun m => mul_nonneg (inv_nonneg.mpr (sq_nonneg (frequencyMagnitude m)))
    (inv_nonneg.mpr (sq_nonneg (frequencyMagnitude (k - m))))) (fun S => sum_inv_frequency_sq_convolution_le S hk)
  exact ⟨h, h.tsum_le_of_sum_le (fun S => sum_inv_frequency_sq_convolution_le S hk)⟩

/-- The same convolution estimate in normalized frequency coordinates.
    Each lattice point has mass `scale⁻¹ ^ 3`. -/
theorem sum_normalized_inv_frequency_sq_convolution_le (S : Finset WaveVector)
    {scale : ℝ} (hscale : 0 < scale) {k : WaveVector} (hk : k ≠ 0) :
    scale⁻¹ ^ 3 * (∑ m ∈ S, ((frequencyMagnitude m / scale) ^ 2)⁻¹ *
      ((frequencyMagnitude (k - m) / scale) ^ 2)⁻¹) ≤ 40 / (frequencyMagnitude k / scale) := by
  calc
    _ = scale * (∑ m ∈ S, (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [div_pow, div_pow, inv_div, inv_div]
      simp only [div_eq_mul_inv]
      have hs : scale⁻¹ ^ 3 * scale ^ 2 * scale ^ 2 = scale := by
        field_simp [hscale.ne']
      calc
        _ = (scale⁻¹ ^ 3 * scale ^ 2 * scale ^ 2) *
            ((frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹) := by ring
        _ = _ := by rw [hs]
    _ ≤ scale * (40 / frequencyMagnitude k) :=
      mul_le_mul_of_nonneg_left (sum_inv_frequency_sq_convolution_le S hk) hscale.le
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring

end NavierStokes
