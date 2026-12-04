import PeriodicDyadicBands
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spatial decay for the explicit dyadic Gaussian kernel

Combining the difference bounds for the bands and the Gaussian windows
gives a summable Fourier amplitude after each coordinate difference.
-/

open Set
open scoped InnerProductSpace

namespace NavierStokes

theorem map_iterate_fwdDiff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (L : G →+ H) (d : WaveVector) (f : WaveVector → G) (m : ℕ) (n : WaveVector) :
    ((fwdDiff d)^[m] (L ∘ f)) n = L (((fwdDiff d)^[m] f) n) := by
  induction m generalizing n with
  | zero => rfl
  | succ m hm =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ((fwdDiff d)^[m] (L ∘ f)) (n + d) - ((fwdDiff d)^[m] (L ∘ f)) n =
      L (((fwdDiff d)^[m] f) (n + d) - ((fwdDiff d)^[m] f) n)
    rw [hm, hm, map_sub]

theorem norm_iterate_fwdDiff_mul_le {m : ℕ} (d : WaveVector) {s A B : ℝ}
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : WaveVector → ℂ}
    (hf : ∀ j ≤ m, ∀ n, ‖((fwdDiff d)^[j] f) n‖ ≤ A * s ^ j)
    (hg : ∀ j ≤ m, ∀ n, ‖((fwdDiff d)^[j] g) n‖ ≤ B * s ^ j) (n : WaveVector) :
    ‖((fwdDiff d)^[m] (f * g)) n‖ ≤ (2 : ℝ) ^ m * A * B * s ^ m := by
  induction m generalizing A B f g with
  | zero =>
    have hn := mul_le_mul (hf 0 le_rfl n) (hg 0 le_rfl n)
      (norm_nonneg _) (mul_nonneg hA (pow_nonneg hs _))
    simpa only [Function.iterate_zero_apply, Pi.mul_apply, norm_mul, pow_zero, mul_one, one_mul] using hn
  | succ m ih =>
    let gshift (a : WaveVector) := g (a + d)
    have he : fwdDiff d (f * g) = fwdDiff d f * gshift + f * fwdDiff d g := by
      funext a
      simp only [fwdDiff, Pi.mul_apply, Pi.add_apply, gshift]
      ring
    have hdf : ∀ j ≤ m, ∀ a, ‖((fwdDiff d)^[j] (fwdDiff d f)) a‖ ≤ (A * s) * s ^ j := by
      intro j hj a
      have h := hf (j + 1) (Nat.succ_le_succ hj) a
      simpa only [Function.iterate_succ_apply, pow_succ', mul_assoc] using h
    have hdg : ∀ j ≤ m, ∀ a, ‖((fwdDiff d)^[j] (fwdDiff d g)) a‖ ≤ (B * s) * s ^ j := by
      intro j hj a
      have h := hg (j + 1) (Nat.succ_le_succ hj) a
      simpa only [Function.iterate_succ_apply, pow_succ', mul_assoc] using h
    have hgs : ∀ j ≤ m, ∀ a, ‖((fwdDiff d)^[j] gshift) a‖ ≤ B * s ^ j := by
      intro j hj a
      exact (congrArg norm (fwdDiff_iter_comp_add d g d j a)).le.trans (hg j (hj.trans (Nat.le_succ m)) (a + d))
    have hfirst := ih (mul_nonneg hA hs) hB hdf hgs
    have hsecond := ih hA (mul_nonneg hB hs) (fun j hj => hf j (hj.trans (Nat.le_succ m))) hdg
    rw [Function.iterate_succ_apply, he, fwdDiff_iter_add, Pi.add_apply]
    calc
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hfirst hsecond)
      _ = _ := by rw [pow_succ (2 : ℝ), pow_succ s]; ring

private theorem waveBox_mem_of_axis_shift_mem (M : ℕ) (i : Fin 3) {n : WaveVector}
    (hn : n + Pi.single i (1 : ℤ) ∈ waveBox M) : n ∈ waveBox (M + 1) := by
  let e : WaveVector := Pi.single i 1
  apply mem_waveBox.mpr
  intro j
  have hj : |((n + e) j : ℝ)| ≤ M := (mem_waveBox.mp hn) j
  have he : |(e j : ℝ)| ≤ 1 := by
    by_cases hji : j = i
    · subst j
      simp [e]
    · simp [e, Pi.single_eq_of_ne hji]
  calc
    _ = |((n + e) j : ℝ) - (e j : ℝ)| := by simp [Pi.add_apply, Int.cast_add]
    _ ≤ |((n + e) j : ℝ)| + |(e j : ℝ)| := abs_sub _ _
    _ ≤ ((M : ℝ) + 1) := add_le_add hj he
    _ = _ := by push_cast; ring

private theorem iterate_fwdDiff_zero_off_waveBox {a : WaveVector → ℂ} {M : ℕ}
    (ha : ∀ n ∉ waveBox M, a n = 0) (i : Fin 3) (m : ℕ) {n : WaveVector}
    (hn : n ∉ waveBox (M + m)) : ((fwdDiff (Pi.single i (1 : ℤ)))^[m] a) n = 0 := by
  induction m generalizing n with
  | zero => exact ha n (by simpa only [Nat.add_zero] using hn)
  | succ m hm =>
    have hn' : n ∉ waveBox (M + m) := fun hk => hn (mem_waveBox.mpr fun j =>
      ((mem_waveBox.mp hk) j).trans (by push_cast; linarith))
    have hn'' : n + Pi.single i (1 : ℤ) ∉ waveBox (M + m) := fun hk =>
      hn (by simpa only [Nat.add_assoc] using waveBox_mem_of_axis_shift_mem (M + m) i hk)
    rw [Function.iterate_succ_apply']
    change ((fwdDiff (Pi.single i (1 : ℤ)))^[m] a) (n + Pi.single i (1 : ℤ)) -
      ((fwdDiff (Pi.single i (1 : ℤ)))^[m] a) n = 0
    rw [hm hn'', hm hn', sub_self]

theorem card_enlarged_waveBox_le (m : ℕ) {A R : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) :
    ((waveBox (⌈A * R⌉₊ + m)).card : ℝ) ≤ (2 * A + 2 * (m : ℝ) + 3) ^ 3 * R ^ 3 := by
  let B := A * R
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hceil : (⌈B⌉₊ : ℝ) < B + 1 := Nat.ceil_lt_add_one (by dsimp only [B]; positivity)
  have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [waveBox_card_eq]
  push_cast
  calc
    _ ≤ ((2 * A + 2 * (m : ℝ) + 3) * R) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ 2 * B + (2 * (m : ℝ) + 3) := by linarith only [hceil]
        _ = 2 * A * R + (2 * (m : ℝ) + 3) := by dsimp only [B]; ring
        _ ≤ 2 * A * R + (2 * (m : ℝ) + 3) * R :=
          add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hR)
        _ = _ := by ring
    _ = _ := by rw [mul_pow]

/-- Absolute-sum estimate for Gaussian kernel amplitudes with smooth rescaled
    symbols. The smaller scale bounds the size of the common lattice support. -/
theorem periodicGaussianKernel_amplitude_fwdDiff_l1_le (m : ℕ)
    (S T : ℤ → Finset WaveVector) (p q : ℤ → WaveVector → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hbox : ∀ l, T l ⊆ waveBox ⌈A * periodicDyadicScale l⌉₊)
    (hzero : ∀ {l k : ℤ}, l ≤ k → ∀ n ∉ S k ∩ T l, p k n * q l n = 0)
    (hp' : ∀ j, ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single i (1 : ℤ)))^[j] (p k)) n‖ ≤ C / periodicDyadicScale k ^ j)
    (hq' : ∀ j, ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single i (1 : ℤ)))^[j] (q k)) n‖ ≤ C / periodicDyadicScale k ^ j) :
    ∃ C ≥ (0 : ℝ), ∀ {l k : ℤ}, 0 ≤ l → l ≤ k → ∀ (i : Fin 3) (v w : WaveVector),
      (∑' n, ‖((fwdDiff (Pi.single i (1 : ℤ)))^[m] (periodicPacketFourierAmplitude
        (periodicGaussianWindow (periodicDyadicScale k)) (periodicGaussianWindow (periodicDyadicScale l))
        (S k) (T l) (p k) (q l) v w)) n‖) ≤
        C / periodicDyadicScale l ^ m := by
  have hGexists (j : ℕ) := norm_mFourierCoeff_periodicGaussianWindow_iterate_axis_fwdDiff_le j 0
  choose Cp hCp hp using hp'
  choose Cq hCq hq using hq'
  choose Cg hCg hg using hGexists
  let Ap := ∑ j ∈ Finset.range (m + 1), (Cp j + Cq j)
  let Ag := ∑ j ∈ Finset.range (m + 1), Cg j
  let L := (2 : ℝ) ^ m
  let U := (2 * A + 2 * (m : ℝ) + 3) ^ 3
  have hAp : 0 ≤ Ap := Finset.sum_nonneg fun j _ => add_nonneg (hCp j) (hCq j)
  have hAg : 0 ≤ Ag := Finset.sum_nonneg fun j _ => hCg j
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hCpq_le (j : ℕ) (hj : j ≤ m) : Cp j + Cq j ≤ Ap :=
    Finset.single_le_sum (fun j _ => add_nonneg (hCp j) (hCq j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hCg_le (j : ℕ) (hj : j ≤ m) : Cg j ≤ Ag :=
    Finset.single_le_sum (fun j _ => hCg j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨U * (L * (L * Ap ^ 2) * (L * Ag ^ 2)), by positivity, ?_⟩
  intro l k hl hlk i v w
  let R := periodicDyadicScale l
  let s := R⁻¹
  let d : WaveVector := Pi.single i 1
  let G := Ag / (R * Real.sqrt R)
  let P (f : WaveVector → ℝ) (n : WaveVector) : ℂ := (f n : ℂ)
  let W (q : ℤ) (b n : WaveVector) := UnitAddTorus.mFourierCoeff (periodicGaussianWindow (periodicDyadicScale q)) (n - b)
  let Pf := P (p k) * P (q l)
  let Gf := (fun n => (starRingEnd ℂ) (W k v n)) * W l w
  let a := periodicPacketFourierAmplitude
    (periodicGaussianWindow (periodicDyadicScale k)) (periodicGaussianWindow R)
    (S k) (T l) (p k) (q l) v w
  have hR : 0 < R := periodicDyadicScale_pos l
  have hR₁ : 1 ≤ R := by
    simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hl
  have hs : 0 ≤ s := inv_nonneg.mpr hR.le
  have hG : 0 ≤ G := div_nonneg hAg (mul_nonneg hR.le (Real.sqrt_nonneg R))
  have hPbound (t : ℤ) (ht : l ≤ t) (j : ℕ) (f : WaveVector → ℝ) (b : WaveVector)
      (hf : ‖((fwdDiff d)^[j] f) b‖ ≤ Ap / periodicDyadicScale t ^ j) :
      ‖((fwdDiff d)^[j] (P f)) b‖ ≤ Ap * s ^ j := by
    rw [show ((fwdDiff d)^[j] (P f)) b = (((fwdDiff d)^[j] f) b : ℂ) from
      map_iterate_fwdDiff Complex.ofRealHom.toAddMonoidHom d f j b, Complex.norm_real]
    calc
      _ ≤ Ap / periodicDyadicScale t ^ j := hf
      _ ≤ Ap / R ^ j := div_le_div_of_nonneg_left hAp (pow_pos hR _)
        (pow_le_pow_left₀ hR.le (periodicDyadicScale_mono ht) _)
      _ = _ := by simp only [s, inv_pow, div_eq_mul_inv]
  have hWbound (q : ℤ) (hq : l ≤ q) (j : ℕ) (hj : j ≤ m) (b t : WaveVector) :
      ‖((fwdDiff d)^[j] (W q b)) t‖ ≤ G * s ^ j := by
    let Q := periodicDyadicScale q
    have hRQ : R ≤ Q := periodicDyadicScale_mono hq
    have hQ := hR.trans_le hRQ
    have hfactor : R * Real.sqrt R ≤ Q * Real.sqrt Q :=
      mul_le_mul hRQ (Real.sqrt_le_sqrt hRQ) (Real.sqrt_nonneg R) hQ.le
    have he : ((fwdDiff d)^[j] (W q b)) t =
        ((fwdDiff d)^[j] (fun n => UnitAddTorus.mFourierCoeff (periodicGaussianWindow Q) n)) (t - b) := by
      simpa only [W, Q, sub_eq_add_neg] using fwdDiff_iter_comp_add d
        (fun n => UnitAddTorus.mFourierCoeff (periodicGaussianWindow Q) n) (-b) j t
    rw [he]
    calc
      _ ≤ Cg j / ((Q * Real.sqrt Q) * Q ^ j) := by
        simpa only [pow_zero, div_one] using hg j (hR₁.trans hRQ) i (t - b)
      _ ≤ Ag / ((Q * Real.sqrt Q) * Q ^ j) := div_le_div_of_nonneg_right (hCg_le j hj) (by positivity)
      _ ≤ Ag / ((R * Real.sqrt R) * R ^ j) := div_le_div_of_nonneg_left hAg (by positivity)
        (mul_le_mul hfactor (pow_le_pow_left₀ hR.le hRQ _) (pow_nonneg hR.le _) (by positivity))
      _ = _ := by
        dsimp only [G, s]
        rw [inv_pow]
        field_simp [hR.ne', (Real.sqrt_pos.mpr hR).ne']
  have hGleft (j : ℕ) (hj : j ≤ m) (b : WaveVector) :
      ‖((fwdDiff d)^[j] (fun a => (starRingEnd ℂ) (W k v a))) b‖ ≤ G * s ^ j := by
    have he := map_iterate_fwdDiff (starRingEnd ℂ).toAddMonoidHom d (W k v) j b
    change ((fwdDiff d)^[j] (fun a => (starRingEnd ℂ) (W k v a))) b =
      (starRingEnd ℂ) (((fwdDiff d)^[j] (W k v)) b) at he
    rw [he, Complex.norm_conj]
    exact hWbound k hlk j hj v b
  have hPf (j : ℕ) (hj : j ≤ m) (b : WaveVector) : ‖((fwdDiff d)^[j] Pf) b‖ ≤ (L * Ap ^ 2) * s ^ j := by
    calc
      _ ≤ (2 : ℝ) ^ j * Ap * Ap * s ^ j := norm_iterate_fwdDiff_mul_le d hs hAp hAp
        (fun a ha t => hPbound k hlk a (p k) t ((hp a i k t).trans (div_le_div_of_nonneg_right
          ((le_add_of_nonneg_right (hCq a)).trans (hCpq_le a (ha.trans hj))) (pow_nonneg (periodicDyadicScale_pos k).le a))))
        (fun a ha t => hPbound l le_rfl a (q l) t ((hq a i l t).trans (div_le_div_of_nonneg_right
          ((le_add_of_nonneg_left (hCp a)).trans (hCpq_le a (ha.trans hj))) (pow_nonneg (periodicDyadicScale_pos l).le a)))) b
      _ = (2 : ℝ) ^ j * Ap ^ 2 * s ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (sq_nonneg _)) (pow_nonneg hs _)
  have hGf (j : ℕ) (hj : j ≤ m) (b : WaveVector) : ‖((fwdDiff d)^[j] Gf) b‖ ≤ (L * G ^ 2) * s ^ j := by
    calc
      _ ≤ (2 : ℝ) ^ j * G * G * s ^ j := norm_iterate_fwdDiff_mul_le d hs hG hG
        (fun a ha => hGleft a (ha.trans hj)) (fun a ha => hWbound l le_rfl a (ha.trans hj) w) b
      _ = (2 : ℝ) ^ j * G ^ 2 * s ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (sq_nonneg _)) (pow_nonneg hs _)
  have hamp : a = Pf * Gf := by
    funext b
    by_cases hb : b ∈ S k ∩ T l
    · exact indicator_of_mem hb _
    · change (↑(S k ∩ T l) : Set WaveVector).indicator _ b =
        (p k b : ℂ) * (q l b : ℂ) * ((starRingEnd ℂ) (W k v b) * W l w b)
      rw [indicator_of_notMem hb, ← Complex.ofReal_mul, hzero hlk b hb, Complex.ofReal_zero, zero_mul]
  let K := L * (L * Ap ^ 2) * (L * Ag ^ 2)
  let M := ⌈A * R⌉₊
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hGsq : G ^ 2 = Ag ^ 2 / R ^ 3 := by
    dsimp only [G]
    rw [div_pow, mul_pow, Real.sq_sqrt hR.le, ← pow_succ]
  have hnorm (b : WaveVector) : ‖((fwdDiff d)^[m] a) b‖ ≤ (K * s ^ m) / R ^ 3 := by
    rw [hamp]
    calc
      _ ≤ L * (L * Ap ^ 2) * (L * G ^ 2) * s ^ m := norm_iterate_fwdDiff_mul_le d hs
        (mul_nonneg hL (sq_nonneg _)) (mul_nonneg hL (sq_nonneg _)) hPf hGf b
      _ = _ := by rw [hGsq]; dsimp only [K]; ring
  have hoff : ∀ b ∉ waveBox M, a b = 0 := by
    intro b hb
    have hmode : b ∉ T l := fun hb' => hb (hbox l hb')
    have hnot : b ∉ (↑(S k ∩ T l) : Set WaveVector) :=
      fun h => hmode (Finset.mem_inter.mp h).2
    exact indicator_of_notMem hnot _
  have hsum : (∑' b, ‖((fwdDiff d)^[m] a) b‖) = ∑ b ∈ waveBox (M + m), ‖((fwdDiff d)^[m] a) b‖ :=
    tsum_eq_sum fun b hb => by rw [iterate_fwdDiff_zero_off_waveBox hoff i m hb, norm_zero]
  change (∑' b, ‖((fwdDiff d)^[m] a) b‖) ≤ (U * K) / R ^ m
  rw [hsum]
  calc
    _ ≤ ∑ _b ∈ waveBox (M + m), (K * s ^ m) / R ^ 3 := Finset.sum_le_sum fun b _ => hnorm b
    _ = ((waveBox (M + m)).card : ℝ) * ((K * s ^ m) / R ^ 3) := by simp [nsmul_eq_mul]
    _ ≤ (U * R ^ 3) * ((K * s ^ m) / R ^ 3) := mul_le_mul_of_nonneg_right (card_enlarged_waveBox_le m hA hR₁)
      (div_nonneg (mul_nonneg hK (pow_nonneg hs _)) (pow_nonneg hR.le _))
    _ = _ := by
      rw [show s ^ m = (R ^ m)⁻¹ by simp only [s, inv_pow]]
      field_simp [hR.ne']

/-- The differentiated Fourier amplitude of the concrete dyadic Gaussian kernel. -/
theorem periodicDyadicKernel_amplitude_fwdDiff_l1_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {l k : ℤ}, 0 ≤ l → l ≤ k → ∀ (i : Fin 3) (v w : WaveVector),
      (∑' n, ‖((fwdDiff (Pi.single i (1 : ℤ)))^[m] (periodicPacketFourierAmplitude
        (periodicGaussianWindow (periodicDyadicScale k)) (periodicGaussianWindow (periodicDyadicScale l))
        (periodicDyadicBandModes k) (periodicDyadicBandModes l) (periodicDyadicBand k) (periodicDyadicBand l) v w)) n‖) ≤
        C / periodicDyadicScale l ^ m := by
  apply periodicGaussianKernel_amplitude_fwdDiff_l1_le m periodicDyadicBandModes periodicDyadicBandModes
    periodicDyadicBand periodicDyadicBand (show 0 ≤ 4 / (2 * Real.pi) by positivity)
    ?_ ?_ norm_periodicDyadicBand_iterate_axis_fwdDiff_le norm_periodicDyadicBand_iterate_axis_fwdDiff_le
  · intro l n hn
    rw [div_mul_eq_mul_div]
    exact (Finset.mem_filter.mp hn).1
  · intro l k _ n hn
    simp only [Finset.mem_inter, not_and_or] at hn
    rcases hn with hn | hn
    · rw [periodicDyadicBand_eq_zero_of_notMem hn, zero_mul]
    · rw [periodicDyadicBand_eq_zero_of_notMem hn, mul_zero]

/-- Scale-uniform spatial decay for the concrete periodic dyadic kernel.
    The bound holds at every translated packet position. -/
theorem norm_periodicDyadicGaussianKernel_le_spatial (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {l k : ℤ}, 0 ≤ l → l ≤ k → ∀ (i : Fin 3) (z w : PacketTorus × WaveVector),
      ‖periodicPacketKernel
        (periodicGaussianWindow (periodicDyadicScale k)) (periodicGaussianWindow (periodicDyadicScale l))
        (periodicDyadicBandModes k) (periodicDyadicBandModes l) (periodicDyadicBand k) (periodicDyadicBand l) z w‖ ≤
        C / (1 + periodicDyadicScale l * ‖(z.1 - w.1) i‖) ^ m := by
  obtain ⟨C₀, hC₀, hA₀⟩ := periodicDyadicKernel_amplitude_fwdDiff_l1_le 0
  obtain ⟨Cₘ, _, hAₘ⟩ := periodicDyadicKernel_amplitude_fwdDiff_l1_le m
  refine ⟨(2 : ℝ) ^ m * max C₀ Cₘ, mul_nonneg (by positivity) (hC₀.trans (le_max_left _ _)), ?_⟩
  intro l k hl hlk i z w
  let g := periodicGaussianWindow (periodicDyadicScale k)
  let h := periodicGaussianWindow (periodicDyadicScale l)
  have hbase := norm_periodicPacketKernel_mul_coordinate_pow_le g h (periodicDyadicBandModes k)
    (periodicDyadicBandModes l) (periodicDyadicBand k) (periodicDyadicBand l) z w i 0
  simp only [pow_zero, one_mul] at hbase
  have hK := hbase.trans (by simpa only [pow_zero, div_one] using hA₀ hl hlk i z.2 w.2)
  refine norm_periodicPacketKernel_le_of_axis_difference_bound g h _ _ _ _ z w i m
    (periodicDyadicScale_pos l) (hK.trans (le_max_left C₀ Cₘ)) ?_
  exact (hAₘ hl hlk i z.2 w.2).trans
    (div_le_div_of_nonneg_right (le_max_right C₀ Cₘ) (pow_nonneg (periodicDyadicScale_pos l).le m))

theorem norm_periodicDyadicGaussianKernel_le_frequency_of_profiles (N : ℕ)
    (p q : ℤ → WaveVector → ℝ) (hp : ∀ k n, |p k n| ≤ 1) (hq : ∀ k n, |q k n| ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ {l k : ℤ}, 0 ≤ l → l ≤ k → k ≤ l + 1 → ∀ (z w : PacketTorus × WaveVector),
      ‖periodicPacketKernel
        (periodicGaussianWindow (periodicDyadicScale k)) (periodicGaussianWindow (periodicDyadicScale l))
        (periodicDyadicBandModes k) (periodicDyadicBandModes l) (p k) (q l) z w‖ ≤
        C / (1 + frequencyMagnitude (z.2 - w.2) / periodicDyadicScale l) ^ N := by
  let B := (8 / (2 * Real.pi) + 3) ^ 3
  let C₀ := B * periodicGaussianDecayConstant N ^ 2 * (2 * Real.sqrt 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀ * (2 : ℝ) ^ N, by positivity, ?_⟩
  intro l k hl hlk hkl z w
  let R := periodicDyadicScale l
  let Q := periodicDyadicScale k
  let d := frequencyMagnitude (z.2 - w.2)
  have hd : 0 ≤ d := frequencyMagnitude_nonneg _
  have hR : 0 < R := periodicDyadicScale_pos l
  have hRQ : R ≤ Q := periodicDyadicScale_mono hlk
  have hQ := hR.trans_le hRQ
  have hQ₁ : 1 ≤ Q := by
    simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono (hl.trans hlk)
  have hcomp : Q ≤ 2 * R := (periodicDyadicScale_mono hkl).trans_eq (by
    simp [periodicDyadicScale, R, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm])
  have hcard : ((periodicDyadicBandModes k ∩ periodicDyadicBandModes l).card : ℝ) ≤ B * Q ^ 3 := by
    apply le_trans _ (card_periodicDyadicBandModes_le hQ₁)
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hwidth : (1 + d / R) / 2 ≤ 1 + d / Q := by
    have hdiv := div_le_div_of_nonneg_left hd (show 0 < Q / 2 by positivity)
      (by linarith only [hcomp] : Q / 2 ≤ R)
    rw [div_div_eq_mul_div] at hdiv
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have he : d * 2 / Q = 2 * (d / Q) := by ring
    linarith only [hdiv, he]
  have hpos : 0 < (1 + d / R) / 2 := by positivity
  calc
    _ ≤ C₀ / (1 + d / Q) ^ N := norm_periodicGaussianPacketKernel_le _ _ _ _ z w N hR hRQ
      (by norm_num) hcomp hB (fun n _ => hp k n) (fun n _ => hq l n) hcard
    _ ≤ C₀ / ((1 + d / R) / 2) ^ N := div_le_div_of_nonneg_left hC₀ (pow_pos hpos _)
      (pow_le_pow_left₀ hpos.le hwidth _)
    _ = _ := by rw [div_pow, div_div_eq_mul_div]

theorem norm_periodicDyadicGaussianKernel_le_frequency (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {l k : ℤ}, 0 ≤ l → l ≤ k → k ≤ l + 1 → ∀ (z w : PacketTorus × WaveVector),
      ‖periodicPacketKernel
        (periodicGaussianWindow (periodicDyadicScale k)) (periodicGaussianWindow (periodicDyadicScale l))
        (periodicDyadicBandModes k) (periodicDyadicBandModes l) (periodicDyadicBand k) (periodicDyadicBand l) z w‖ ≤
        C / (1 + frequencyMagnitude (z.2 - w.2) / periodicDyadicScale l) ^ N :=
  norm_periodicDyadicGaussianKernel_le_frequency_of_profiles N periodicDyadicBand periodicDyadicBand
    abs_periodicDyadicBand_le_one abs_periodicDyadicBand_le_one

/-- Decay in each coordinate gives joint decay in their sum. -/
theorem le_inverse_add_pow_of_le_each (N : ℕ) {K x y Cs Cf : ℝ}
    (hK : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hCs : 0 ≤ Cs)
    (hS : K ≤ Cs / (1 + x) ^ (N * 2)) (hF : K ≤ Cf / (1 + y) ^ (N * 2)) :
    K ≤ Real.sqrt (Cs * Cf) / (1 + x + y) ^ N := by
  have hx' : 0 < 1 + x := by positivity
  have hy' : 0 < 1 + y := by positivity
  have hKx : K * (1 + x) ^ (N * 2) ≤ Cs := (le_div_iff₀ (pow_pos hx' _)).mp hS
  have hKy : K * (1 + y) ^ (N * 2) ≤ Cf := (le_div_iff₀ (pow_pos hy' _)).mp hF
  have hsq : (K * (1 + x) ^ N * (1 + y) ^ N) ^ 2 ≤ Cs * Cf := by
    calc
      _ = (K * (1 + x) ^ (N * 2)) * (K * (1 + y) ^ (N * 2)) := by rw [pow_mul, pow_mul]; ring
      _ ≤ _ := mul_le_mul hKx hKy (mul_nonneg hK (pow_nonneg hy'.le _)) hCs
  have hroot : K * (1 + x) ^ N * (1 + y) ^ N ≤ Real.sqrt (Cs * Cf) := by
    simpa only [Real.sqrt_sq (show 0 ≤ K * (1 + x) ^ N * (1 + y) ^ N by positivity)] using Real.sqrt_le_sqrt hsq
  change K ≤ Real.sqrt (Cs * Cf) / (1 + x + y) ^ N
  rw [le_div_iff₀ (pow_pos (by positivity : 0 < 1 + x + y) _)]
  calc
    _ ≤ K * ((1 + x) * (1 + y)) ^ N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by nlinarith only [mul_nonneg hx hy]) _) hK
    _ = K * (1 + x) ^ N * (1 + y) ^ N := by rw [mul_pow, mul_assoc]
    _ ≤ _ := hroot

/-- Joint spatial and frequency decay of the concrete interscale kernel on
    overlapping dyadic bands, at arbitrary polynomial order. -/
theorem norm_periodicDyadicGaussianKernel_le_phase (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {l k : ℤ}, 0 ≤ l → l ≤ k → k ≤ l + 1 →
      ∀ (i : Fin 3) (z w : PacketTorus × WaveVector),
      ‖periodicPacketKernel
        (periodicGaussianWindow (periodicDyadicScale k)) (periodicGaussianWindow (periodicDyadicScale l))
        (periodicDyadicBandModes k) (periodicDyadicBandModes l) (periodicDyadicBand k) (periodicDyadicBand l) z w‖ ≤
        C / (1 + periodicDyadicScale l * ‖(z.1 - w.1) i‖ + frequencyMagnitude (z.2 - w.2) / periodicDyadicScale l) ^ N := by
  obtain ⟨Cs, hCs, hS⟩ := norm_periodicDyadicGaussianKernel_le_spatial (N * 2)
  obtain ⟨Cf, _, hF⟩ := norm_periodicDyadicGaussianKernel_le_frequency (N * 2)
  refine ⟨Real.sqrt (Cs * Cf), Real.sqrt_nonneg _, fun {l k} hl hlk hkl i z w => ?_⟩
  have hR := (periodicDyadicScale_pos l).le
  exact le_inverse_add_pow_of_le_each N (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))
    (div_nonneg (frequencyMagnitude_nonneg _) hR) hCs (hS hl hlk i z w) (hF hl hlk hkl z w)

theorem periodicDyadicBandModes_eq_empty_of_nonpos {k : ℤ} (hk : k ≤ 0) :
    periodicDyadicBandModes k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have hn₀ : n ≠ 0 := fun h => periodicDyadicBandModes_zero_notMem k (h ▸ hn)
  have hsome : ∃ i, n i ≠ 0 := by
    by_contra! hz
    exact hn₀ (funext hz)
  obtain ⟨i, hi⟩ := hsome
  have hiabs : (1 : ℝ) ≤ |(n i : ℝ)| := by
    have hh : (0 : ℤ) < |n i| := abs_pos.mpr hi
    have hi' : (1 : ℤ) ≤ |n i| := by omega
    exact_mod_cast hi'
  have hfreq : 2 * Real.pi ≤ frequencyMagnitude n := by
    simpa only [frequencyMagnitude, mul_one] using
      mul_le_mul_of_nonneg_left (hiabs.trans (wave_coordinate_le n i)) (by positivity : 0 ≤ 2 * Real.pi)
  have hscale : periodicDyadicScale k ≤ 1 := by
    simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  have hhi := (mem_periodicDyadicBandModes.mp hn).2
  nlinarith only [hhi, hfreq, hscale, Real.pi_gt_three]

private theorem periodicPacketKernel_norm_comm (g h : C(PacketTorus, ℂ)) (S T : Finset WaveVector)
    (p q : WaveVector → ℝ) (z w : PacketTorus × WaveVector) :
    ‖periodicPacketKernel g h S T p q z w‖ = ‖periodicPacketKernel h g T S q p w z‖ := by
  unfold periodicPacketKernel
  rw [← inner_conj_symm (𝕜 := ℂ), Complex.norm_conj]

/-- A row or column of the concrete frame kernel meets only its own scale
    and the two neighboring scales. -/
theorem periodicDyadicMultiscaleKernel_eq_zero_of_scale_gap {z w : PeriodicFramePhase}
    (hsep : w.1 + 2 ≤ z.1 ∨ z.1 + 2 ≤ w.1) :
    periodicMultiscaleKernel (fun k => periodicGaussianWindow (periodicDyadicScale k))
      periodicDyadicBandModes periodicDyadicBand z w = 0 := by
  have hdis : Disjoint (periodicDyadicBandModes z.1) (periodicDyadicBandModes w.1) := by
    rcases hsep with h | h
    · exact (periodicDyadicBandModes_disjoint_of_gap h).symm
    · exact periodicDyadicBandModes_disjoint_of_gap h
  rw [periodicMultiscaleKernel, periodicPacketKernel_eq_sum,
    Finset.disjoint_iff_inter_eq_empty.mp hdis, Finset.sum_empty]

/-- Scale-uniform phase decay of the concrete multiscale kernel. The bound
    uses the smaller of the two physical frequencies, and includes the zero
    blocks between disjoint bands. -/
theorem norm_periodicDyadicMultiscaleKernel_le_phase (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) (z w : PeriodicFramePhase),
      let R := periodicDyadicScale (min z.1 w.1)
      ‖periodicMultiscaleKernel (fun k => periodicGaussianWindow (periodicDyadicScale k))
        periodicDyadicBandModes periodicDyadicBand z w‖ ≤
        C / (1 + R * ‖(z.2.1 - w.2.1) i‖ + frequencyMagnitude (z.2.2 - w.2.2) / R) ^ N := by
  obtain ⟨C, hC, h⟩ := norm_periodicDyadicGaussianKernel_le_phase N
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  have hord (i : Fin 3) (z w : PeriodicFramePhase) (ho : w.1 ≤ z.1) :
      ‖periodicMultiscaleKernel g periodicDyadicBandModes periodicDyadicBand z w‖ ≤
        C / (1 + periodicDyadicScale w.1 * ‖(z.2.1 - w.2.1) i‖ +
          frequencyMagnitude (z.2.2 - w.2.2) / periodicDyadicScale w.1) ^ N := by
    by_cases hlow : w.1 ≤ 0
    · have hzero : periodicMultiscaleKernel g periodicDyadicBandModes periodicDyadicBand z w = 0 := by
        rw [periodicMultiscaleKernel, periodicPacketKernel_eq_sum,
          periodicDyadicBandModes_eq_empty_of_nonpos hlow, Finset.inter_empty, Finset.sum_empty]
      rw [hzero, norm_zero]
      have hR := periodicDyadicScale_pos w.1
      have hf := frequencyMagnitude_nonneg (z.2.2 - w.2.2)
      positivity
    · by_cases hsep : w.1 + 2 ≤ z.1
      · have hzero : periodicMultiscaleKernel g periodicDyadicBandModes periodicDyadicBand z w = 0 :=
          periodicDyadicMultiscaleKernel_eq_zero_of_scale_gap (Or.inl hsep)
        rw [hzero, norm_zero]
        have hR := periodicDyadicScale_pos w.1
        have hf := frequencyMagnitude_nonneg (z.2.2 - w.2.2)
        positivity
      · exact h (show 0 ≤ w.1 by omega) ho (show z.1 ≤ w.1 + 1 by omega) i z.2 w.2
  refine ⟨C, hC, fun i z w => ?_⟩
  dsimp only
  by_cases ho : w.1 ≤ z.1
  · rw [min_eq_right ho]
    exact hord i z w ho
  · have ho' := le_of_not_ge ho
    have hs : ‖periodicMultiscaleKernel g periodicDyadicBandModes periodicDyadicBand z w‖ =
        ‖periodicMultiscaleKernel g periodicDyadicBandModes periodicDyadicBand w z‖ :=
      periodicPacketKernel_norm_comm _ _ _ _ _ _ _ _
    have hd : frequencyMagnitude (w.2.2 - z.2.2) = frequencyMagnitude (z.2.2 - w.2.2) := by
      rw [show w.2.2 - z.2.2 = -(z.2.2 - w.2.2) by abel, frequencyMagnitude_neg]
    have hx : ‖(w.2.1 - z.2.1) i‖ = ‖(z.2.1 - w.2.1) i‖ := by
      rw [show w.2.1 - z.2.1 = -(z.2.1 - w.2.1) by abel, Pi.neg_apply, norm_neg]
    rw [min_eq_left ho']
    change ‖periodicMultiscaleKernel g periodicDyadicBandModes periodicDyadicBand z w‖ ≤ _
    rw [hs]
    simpa only [hx, hd] using hord i w z ho'

end NavierStokes
