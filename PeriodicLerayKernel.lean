import PeriodicAnnularInverse
import PeriodicDyadicSchur

/-!
# Periodic reproducing kernel with the Leray projection

The entries of the Leray matrix can be placed on the analysis band in the
kernel of synthesis followed by reanalysis. The smooth band limits both the
Fourier support and the derivatives of each rescaled entry.
-/

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "Phase" => PeriodicFramePhase
local notation "g" => fun k : ℤ => periodicGaussianWindow (periodicDyadicScale k)
local notation "S" => periodicDyadicBandModes
local notation "p" => periodicDyadicBand

/-- One matrix entry of the dyadic kernel for synthesis, Leray projection,
    and reanalysis. -/
noncomputable def periodicDyadicLerayKernel (i j : Fin 3) (z w : Phase) : ℂ :=
  periodicPacketKernel (g z.1) (g w.1) (S z.1) (S w.1) (periodicAnnularLeraySymbol i j z.1) (p w.1) z.2 w.2

private theorem abs_periodicAnnularLeraySymbol_le_one (i j : Fin 3) (k : ℤ) (n : WaveVector) :
    |periodicAnnularLeraySymbol i j k n| ≤ 1 := by
  rw [periodicAnnularLeraySymbol_eq, abs_mul]
  refine (mul_le_mul (abs_periodicDyadicBand_le_one k n) ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  by_cases hn : n = 0
  · subst n
    by_cases hij : i = j <;> simp [hij]
  have hlen : 0 < waveLengthSq n := waveLengthSq_pos hn
  have hratio : |(n i : ℝ) * (n j : ℝ) / waveLengthSq n| ≤ 1 := by
    rw [abs_div, abs_of_pos hlen, div_le_one hlen, abs_mul]
    calc
      _ ≤ Real.sqrt (waveLengthSq n) * Real.sqrt (waveLengthSq n) :=
        mul_le_mul (wave_coordinate_le n i) (wave_coordinate_le n j) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [← pow_two, Real.sq_sqrt hlen.le]
  by_cases hij : i = j
  · subst j
    have hn₀ : 0 ≤ (n i : ℝ) * (n i : ℝ) / waveLengthSq n := div_nonneg (mul_self_nonneg _) hlen.le
    rw [abs_of_nonneg hn₀] at hratio
    rw [if_pos rfl, abs_of_nonneg (sub_nonneg.mpr hratio)]
    exact sub_le_self _ hn₀
  · simpa only [if_neg hij, zero_sub, abs_neg] using hratio

theorem measurable_periodicDyadicLerayKernel (i j : Fin 3) :
    Measurable (Function.uncurry (periodicDyadicLerayKernel i j)) := by
  let f (a : (ℤ × ℤ) × (PacketPoint × PacketPoint)) :=
    periodicPacketKernel (g a.1.1) (g a.1.2) (S a.1.1) (S a.1.2)
      (periodicAnnularLeraySymbol i j a.1.1) (p a.1.2) a.2.1 a.2.2
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro kl
    change Measurable (Function.uncurry (periodicPacketKernel (g kl.1) (g kl.2) (S kl.1) (S kl.2)
      (periodicAnnularLeraySymbol i j kl.1) (p kl.2)))
    exact measurable_periodicPacketKernel (g kl.1) (g kl.2) (S kl.1) (S kl.2)
      (periodicAnnularLeraySymbol i j kl.1) (p kl.2)
  change Measurable (f ∘ fun zw : Phase × Phase => ((zw.1.1, zw.2.1), (zw.1.2, zw.2.2)))
  exact hf.comp ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd))

theorem periodicDyadicLerayKernel_eq_zero_of_scale_gap (i j : Fin 3) {z w : Phase}
    (hgap : w.1 + 2 ≤ z.1 ∨ z.1 + 2 ≤ w.1) : periodicDyadicLerayKernel i j z w = 0 := by
  have hdis : Disjoint (S z.1) (S w.1) := by
    rcases hgap with h | h
    · exact (periodicDyadicBandModes_disjoint_of_gap h).symm
    · exact periodicDyadicBandModes_disjoint_of_gap h
  rw [periodicDyadicLerayKernel, periodicPacketKernel_eq_sum, Finset.disjoint_iff_inter_eq_empty.mp hdis, Finset.sum_empty]

theorem periodicDyadicLerayKernel_eq_zero_of_min_nonpos (i j : Fin 3) {z w : Phase}
    (h : min z.1 w.1 ≤ 0) : periodicDyadicLerayKernel i j z w = 0 := by
  rw [periodicDyadicLerayKernel, periodicPacketKernel_eq_sum]
  by_cases hzw : z.1 ≤ w.1
  · rw [min_eq_left hzw] at h
    rw [periodicDyadicBandModes_eq_empty_of_nonpos h, Finset.empty_inter, Finset.sum_empty]
  · rw [min_eq_right (le_of_not_ge hzw)] at h
    rw [periodicDyadicBandModes_eq_empty_of_nonpos h, Finset.inter_empty, Finset.sum_empty]

/-- Both placements of the matrix entry give the same kernel, since its
    Fourier multiplier is real and acts on the common modes. -/
theorem periodicDyadicLerayKernel_eq_input_symbol (i j : Fin 3) (z w : Phase) :
    periodicDyadicLerayKernel i j z w =
      periodicPacketKernel (g z.1) (g w.1) (S z.1) (S w.1) (p z.1) (periodicAnnularLeraySymbol i j w.1) z.2 w.2 := by
  rw [periodicDyadicLerayKernel, periodicPacketKernel_eq_sum, periodicPacketKernel_eq_sum]
  exact Finset.sum_congr rfl fun n _ => by
    simp only [periodicAnnularLeraySymbol_eq, Complex.ofReal_mul]
    ring

theorem norm_periodicDyadicLerayKernel_comm (i j : Fin 3) (z w : Phase) :
    ‖periodicDyadicLerayKernel i j z w‖ = ‖periodicDyadicLerayKernel i j w z‖ := by
  rw [periodicDyadicLerayKernel_eq_input_symbol i j w z]
  unfold periodicDyadicLerayKernel periodicPacketKernel
  rw [← inner_conj_symm (𝕜 := ℂ), Complex.norm_conj]

private theorem periodicDyadicLerayKernel_amplitude_fwdDiff_l1_le (i j : Fin 3) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {l k : ℤ}, 0 ≤ l → l ≤ k → ∀ (t : Fin 3) (v w : WaveVector),
      (∑' n, ‖((fwdDiff (Pi.single t (1 : ℤ)))^[m] (periodicPacketFourierAmplitude
        (g k) (g l) (S k) (S l) (periodicAnnularLeraySymbol i j k) (p l) v w)) n‖) ≤
        C / periodicDyadicScale l ^ m := by
  apply periodicGaussianKernel_amplitude_fwdDiff_l1_le m S S (periodicAnnularLeraySymbol i j) p
    (show 0 ≤ 4 / (2 * Real.pi) by positivity) ?_ ?_ ?_ norm_periodicDyadicBand_iterate_axis_fwdDiff_le
  · intro l n hn
    rw [div_mul_eq_mul_div]
    exact (Finset.mem_filter.mp hn).1
  · intro l k _ n hn
    simp only [Finset.mem_inter, not_and_or] at hn
    rcases hn with hn | hn
    · rw [periodicAnnularLeraySymbol_eq, periodicDyadicBand_eq_zero_of_notMem hn, zero_mul, zero_mul]
    · rw [periodicDyadicBand_eq_zero_of_notMem hn, mul_zero]
  · intro r
    obtain ⟨C, hC, h⟩ := norm_periodicAnnularLeraySymbol_iterate_axis_fwdDiff_le r
    exact ⟨C, hC, h i j⟩

private theorem norm_periodicDyadicLerayKernel_le_spatial (i j : Fin 3) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {l k : ℤ}, 0 ≤ l → l ≤ k → ∀ (t : Fin 3) (z w : PacketPoint),
      ‖periodicDyadicLerayKernel i j (k, z) (l, w)‖ ≤
        C / (1 + periodicDyadicScale l * ‖(z.1 - w.1) t‖) ^ m := by
  obtain ⟨C₀, hC₀, hA₀⟩ := periodicDyadicLerayKernel_amplitude_fwdDiff_l1_le i j 0
  obtain ⟨Cₘ, _, hAₘ⟩ := periodicDyadicLerayKernel_amplitude_fwdDiff_l1_le i j m
  refine ⟨(2 : ℝ) ^ m * max C₀ Cₘ, mul_nonneg (by positivity) (hC₀.trans (le_max_left _ _)), ?_⟩
  intro l k hl hlk t z w
  let q := periodicAnnularLeraySymbol i j k
  have hbase := norm_periodicPacketKernel_mul_coordinate_pow_le (g k) (g l) (S k) (S l) q (p l) z w t 0
  simp only [pow_zero, one_mul] at hbase
  have hK := hbase.trans (by simpa only [pow_zero, div_one] using hA₀ hl hlk t z.2 w.2)
  exact norm_periodicPacketKernel_le_of_axis_difference_bound (g k) (g l) (S k) (S l) q (p l) z w t m
    (periodicDyadicScale_pos l) (hK.trans (le_max_left C₀ Cₘ))
    ((hAₘ hl hlk t z.2 w.2).trans
      (div_le_div_of_nonneg_right (le_max_right C₀ Cₘ) (pow_nonneg (periodicDyadicScale_pos l).le m)))

/-- All-order joint decay of the genuine projected kernel in the periodic
    phase distance. The constants are uniform across the active shells. -/
theorem norm_periodicDyadicLerayKernel_le_distance (i j : Fin 3) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ z w : Phase,
      ‖periodicDyadicLerayKernel i j z w‖ ≤ C / (1 + periodicDyadicPhaseDistance z w) ^ N := by
  obtain ⟨Cs, hCs, hS⟩ := norm_periodicDyadicLerayKernel_le_spatial i j (N * 2)
  obtain ⟨Cf, _, hF⟩ := norm_periodicDyadicGaussianKernel_le_frequency_of_profiles (N * 2)
    (periodicAnnularLeraySymbol i j) p (abs_periodicAnnularLeraySymbol_le_one i j) abs_periodicDyadicBand_le_one
  let C := Real.sqrt (Cs * Cf)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC, ?_⟩
  have hordered (z w : Phase) (horder : w.1 ≤ z.1) :
      ‖periodicDyadicLerayKernel i j z w‖ ≤ C / (1 + periodicDyadicPhaseDistance z w) ^ N := by
    have hpos : 0 ≤ periodicDyadicPhaseDistance z w :=
      periodicPacketDistance_nonneg (periodicDyadicScale_pos _).le z.2 w.2
    have hnum : 0 ≤ C / (1 + periodicDyadicPhaseDistance z w) ^ N := by positivity
    by_cases hlo : w.1 ≤ 0
    · rw [periodicDyadicLerayKernel_eq_zero_of_min_nonpos i j (by rwa [min_eq_right horder]), norm_zero]
      exact hnum
    by_cases hgap : w.1 + 2 ≤ z.1
    · rw [periodicDyadicLerayKernel_eq_zero_of_scale_gap i j (Or.inl hgap), norm_zero]
      exact hnum
    let R := periodicDyadicScale w.1
    let x := z.2.1 - w.2.1
    obtain ⟨t, _, ht⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun j => ‖x j‖) Finset.univ_nonempty
    have hx : ‖x‖ = ‖x t‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (x t))).mpr (fun l => ht l (Finset.mem_univ l))) (norm_le_pi_norm x t)
    have hDs := hS (by omega : 0 ≤ w.1) horder t z.2 w.2
    have hDf := hF (by omega : 0 ≤ w.1) horder (by omega : z.1 ≤ w.1 + 1) z.2 w.2
    rw [periodicDyadicPhaseDistance, min_eq_right horder]
    change ‖periodicDyadicLerayKernel i j z w‖ ≤ C / (1 + (R * ‖x‖ + frequencyMagnitude (z.2.2 - w.2.2) / R)) ^ N
    rw [hx, ← add_assoc]
    exact le_inverse_add_pow_of_le_each N (norm_nonneg _) (mul_nonneg (periodicDyadicScale_pos _).le (norm_nonneg _))
      (div_nonneg (frequencyMagnitude_nonneg _) (periodicDyadicScale_pos _).le) hCs hDs hDf
  intro z w
  by_cases horder : w.1 ≤ z.1
  · exact hordered z w horder
  · rw [norm_periodicDyadicLerayKernel_comm i j z w, periodicDyadicPhaseDistance_comm z w]
    exact hordered w z (le_of_not_ge horder)

/-- Uniform absolute row mass for each matrix entry of the projected kernel. -/
theorem lintegral_periodicDyadicLerayKernel_row_le (i j : Fin 3) :
    ∃ C ≥ (0 : ℝ), ∀ z : Phase,
      (∫⁻ w, ‖periodicDyadicLerayKernel i j z w‖ₑ ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal C :=
  lintegral_periodicPhaseKernel_row_le (periodicDyadicLerayKernel i j) (measurable_periodicDyadicLerayKernel i j)
    (fun _ _ h => periodicDyadicLerayKernel_eq_zero_of_min_nonpos i j h)
    (fun _ _ h => periodicDyadicLerayKernel_eq_zero_of_scale_gap i j h)
    (norm_periodicDyadicLerayKernel_le_distance i j 8)

/-- The projected kernel retains any requested power of the phase separation
    in the absolute row integrals. -/
theorem lintegral_periodicDyadicLerayKernel_row_tail_le (i j : Fin 3) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (z : Phase) {L : ℝ}, 0 < L →
      (∫⁻ w in {w | L ≤ periodicDyadicPhaseDistance z w},
        ‖periodicDyadicLerayKernel i j z w‖ₑ ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal (C / L ^ m) :=
  lintegral_periodicPhaseKernel_row_tail_le (periodicDyadicLerayKernel i j) (measurable_periodicDyadicLerayKernel i j)
    (fun _ _ h => periodicDyadicLerayKernel_eq_zero_of_min_nonpos i j h)
    (fun _ _ h => periodicDyadicLerayKernel_eq_zero_of_scale_gap i j h) m
    (norm_periodicDyadicLerayKernel_le_distance i j (m + 8))

end NavierStokes
