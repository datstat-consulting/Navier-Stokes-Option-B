import PeriodicDyadicSchur
import PeriodicLocalizedEnergy
import PeriodicCollarParentGaussianWindowDerivatives

/-!
# Inverse derivatives on the periodic dyadic bands

The rescaled symbols are smooth on the full frequency space and agree with
the inverse of the gradient on each dyadic band.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

private noncomputable def frequencySq (x : Space) : ℝ :=
  ∑ j : Fin 3, ((2 * Real.pi) * x j) ^ 2

private theorem frequencySq_nonneg (x : Space) : 0 ≤ frequencySq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem contDiff_frequencySq : ContDiff ℝ ∞ frequencySq :=
  ContDiff.sum fun j _ => (contDiff_const.mul (contDiff_apply ℝ ℝ j)).pow 2

private noncomputable def lowerCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s - 1)

private noncomputable def upperCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - s / 16)

private noncomputable def annularInverseDenominator (s : ℝ) : ℝ :=
  s + (1 - lowerCutoff s)

private theorem annularInverseDenominator_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < annularInverseDenominator s := by
  rcases hs.eq_or_lt with rfl | hpos
  · norm_num [annularInverseDenominator, lowerCutoff, Real.smoothTransition.zero_of_nonpos]
  · exact add_pos_of_pos_of_nonneg hpos (sub_nonneg.mpr (Real.smoothTransition.le_one _))

private noncomputable def annularInverseProfile (i : Fin 3) (x : Space) : ℝ :=
  (lowerCutoff (frequencySq x) * upperCutoff (frequencySq x) * ((2 * Real.pi) * x i)) /
    annularInverseDenominator (frequencySq x)

private theorem contDiff_annularInverseProfile (i : Fin 3) : ContDiff ℝ ∞ (annularInverseProfile i) := by
  have hlow : ContDiff ℝ ∞ (fun x => lowerCutoff (frequencySq x)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_frequencySq).sub contDiff_const)
  have hhigh : ContDiff ℝ ∞ (fun x => upperCutoff (frequencySq x)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_frequencySq.div_const _))
  exact ((hlow.mul hhigh).mul (contDiff_const.mul (contDiff_apply ℝ ℝ i))).div
    (contDiff_frequencySq.add (contDiff_const.sub hlow))
    (fun x => (annularInverseDenominator_pos (frequencySq_nonneg x)).ne')

private theorem annularInverseProfile_eq_zero_of_large (i : Fin 3) {x : Space} (hx : 32 ≤ frequencySq x) :
    annularInverseProfile i x = 0 := by
  rw [annularInverseProfile, upperCutoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

private theorem annularInverseProfile_eq_div (i : Fin 3) {x : Space}
    (hlo : 1 ≤ frequencySq x) (hhi : frequencySq x ≤ 16) :
    annularInverseProfile i x = (2 * Real.pi) * x i / frequencySq x := by
  have hlow : lowerCutoff (frequencySq x) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hhigh : upperCutoff (frequencySq x) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [annularInverseProfile, annularInverseDenominator, hlow, hhigh]

private noncomputable def annularInverseRadius : ℝ := 6 / (2 * Real.pi)

private theorem frequencySq_ge_of_outside_cube {x : Space}
    (hx : x ∉ Icc (fun _ => -annularInverseRadius) (fun _ => annularInverseRadius)) :
    32 ≤ frequencySq x := by
  obtain ⟨i, hi⟩ : ∃ i, annularInverseRadius < |x i| := by
    by_contra! h
    exact hx ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  have hi' : 6 ≤ (2 * Real.pi) * |x i| := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hi.le
    simpa only [mul_comm] using h
  calc
    (32 : ℝ) ≤ 6 ^ 2 := by norm_num
    _ ≤ ((2 * Real.pi) * |x i|) ^ 2 := pow_le_pow_left₀ (by norm_num) hi' _
    _ = ((2 * Real.pi) * x i) ^ 2 := by simp only [mul_pow, sq_abs]
    _ ≤ frequencySq x := Finset.single_le_sum (fun j _ => sq_nonneg ((2 * Real.pi) * x j)) (Finset.mem_univ i)

/-- The real symbol for the inverse in direction `i`. Multiplication by `-I`
    accounts for the phase of the Fourier derivative. -/
noncomputable def periodicAnnularInverseSymbol (i : Fin 3) (k : ℤ) (n : WaveVector) : ℝ :=
  annularInverseProfile i (fun j => (n j : ℝ) / periodicDyadicScale k)

/-- A finite section containing the entire support of the smooth inverse symbol. -/
noncomputable def periodicAnnularInverseModes (k : ℤ) : Finset WaveVector :=
  waveBox ⌈annularInverseRadius * periodicDyadicScale k⌉₊

theorem periodicAnnularInverseModes_mono : Monotone periodicAnnularInverseModes := by
  intro l k hlk n hn
  have h := Nat.ceil_mono (mul_le_mul_of_nonneg_left (periodicDyadicScale_mono hlk)
    (show 0 ≤ annularInverseRadius by unfold annularInverseRadius; positivity))
  exact mem_waveBox.mpr fun j => ((mem_waveBox.mp hn) j).trans (by exact_mod_cast h)

theorem periodicAnnularInverseSymbol_eq_zero_of_notMem (i : Fin 3) {k : ℤ} {n : WaveVector}
    (hn : n ∉ periodicAnnularInverseModes k) : periodicAnnularInverseSymbol i k n = 0 := by
  apply annularInverseProfile_eq_zero_of_large i (frequencySq_ge_of_outside_cube _)
  intro hx
  apply hn
  apply mem_waveBox.mpr
  intro j
  have hR := periodicDyadicScale_pos k
  have h := abs_le.mpr (And.intro (hx.1 j) (hx.2 j))
  change |(n j : ℝ) / periodicDyadicScale k| ≤ annularInverseRadius at h
  rw [abs_div, abs_of_pos hR] at h
  exact ((div_le_iff₀ hR).mp h).trans (Nat.le_ceil _)

theorem norm_periodicAnnularInverseSymbol_iterate_axis_fwdDiff_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i j : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single j (1 : ℤ)))^[m] (periodicAnnularInverseSymbol i k)) n‖ ≤
        C / periodicDyadicScale k ^ m := by
  have hexists (i : Fin 3) := norm_periodicDyadicRescaled_iterate_axis_fwdDiff_le isCompact_Icc
    (contDiff_annularInverseProfile i) (fun _ hx => annularInverseProfile_eq_zero_of_large i
      (frequencySq_ge_of_outside_cube hx)) m
  choose B hB hdiff using hexists
  refine ⟨∑ i : Fin 3, B i, Finset.sum_nonneg (fun i _ => hB i), fun i j k n => ?_⟩
  exact (hdiff i j k n).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun t _ => hB t) (Finset.mem_univ i)) (pow_nonneg (periodicDyadicScale_pos k).le m))

theorem periodicDyadicBandModes_subset_annularInverseModes (k : ℤ) :
    periodicDyadicBandModes k ⊆ periodicAnnularInverseModes k := by
  intro n hn
  apply mem_waveBox.mpr
  intro i
  refine (wave_coordinate_le n i).trans ((?_: Real.sqrt (waveLengthSq n) ≤ annularInverseRadius * periodicDyadicScale k).trans
    (Nat.le_ceil _))
  have hf := (mem_periodicDyadicBandModes.mp hn).2.le
  have hR := periodicDyadicScale_pos k
  unfold frequencyMagnitude at hf
  rw [annularInverseRadius, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
  rw [mul_comm (Real.sqrt _)]
  exact hf.trans (by linarith)

private theorem frequencySq_rescaled (k : ℤ) (n : WaveVector) :
    frequencySq (fun j => (n j : ℝ) / periodicDyadicScale k) = (frequencyMagnitude n / periodicDyadicScale k) ^ 2 := by
  rw [frequencySq, frequencyMagnitude, div_pow, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg _), waveLengthSq]
  simp only [mul_pow, div_pow, ← Finset.mul_sum, ← Finset.sum_div]
  ring

private noncomputable def annularInverseMagnitudeProfile (x : Space) : ℝ :=
  lowerCutoff (frequencySq x) * upperCutoff (frequencySq x) /
    Real.sqrt (annularInverseDenominator (frequencySq x))

private theorem contDiff_annularInverseMagnitudeProfile : ContDiff ℝ ∞ annularInverseMagnitudeProfile := by
  have hlow : ContDiff ℝ ∞ (fun x => lowerCutoff (frequencySq x)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_frequencySq).sub contDiff_const)
  have hhigh : ContDiff ℝ ∞ (fun x => upperCutoff (frequencySq x)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_frequencySq.div_const _)))
  have hden : ContDiff ℝ ∞ (fun x => annularInverseDenominator (frequencySq x)) :=
    contDiff_frequencySq.add (contDiff_const.sub hlow)
  have hpos (x : Space) : 0 < annularInverseDenominator (frequencySq x) :=
    annularInverseDenominator_pos (frequencySq_nonneg x)
  exact (hlow.mul hhigh).div (hden.sqrt (fun x => (hpos x).ne'))
    (fun x => (Real.sqrt_pos.mpr (hpos x)).ne')

private theorem annularInverseMagnitudeProfile_eq_zero_of_large {x : Space} (hx : 32 ≤ frequencySq x) :
    annularInverseMagnitudeProfile x = 0 := by
  have h : 2 - frequencySq x / 16 ≤ 0 := by linarith only [hx]
  rw [annularInverseMagnitudeProfile, upperCutoff, Real.smoothTransition.zero_of_nonpos h, mul_zero, zero_div]

/-- On a sampled shell this smooth multiplier is the shell scale times
    the inverse gradient multiplier used by the ownership atoms. -/
noncomputable def periodicAnnularInverseMagnitudeSymbol (k : ℤ) (n : WaveVector) : ℝ :=
  annularInverseMagnitudeProfile (fun j => (n j : ℝ) / periodicDyadicScale k)

theorem periodicAnnularInverseMagnitudeSymbol_eq_of_mem {k : ℤ} {n : WaveVector}
    (hn : n ∈ periodicDyadicBandModes k) :
    periodicAnnularInverseMagnitudeSymbol k n = periodicDyadicScale k / frequencyMagnitude n := by
  have hR := periodicDyadicScale_pos k
  have hs := mem_periodicDyadicBandModes.mp hn
  have hlo := (one_le_div hR).mpr hs.1.le
  have hhi := (div_le_iff₀ hR).mpr hs.2.le
  have hfreq : 0 ≤ frequencyMagnitude n / periodicDyadicScale k := zero_le_one.trans hlo
  have hlow : 1 ≤ (frequencyMagnitude n / periodicDyadicScale k) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hlo 2
  have hhigh : (frequencyMagnitude n / periodicDyadicScale k) ^ 2 ≤ 16 := by
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using pow_le_pow_left₀ hfreq hhi 2
  unfold periodicAnnularInverseMagnitudeSymbol annularInverseMagnitudeProfile
  rw [frequencySq_rescaled]
  have hl : lowerCutoff ((frequencyMagnitude n / periodicDyadicScale k) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hu : upperCutoff ((frequencyMagnitude n / periodicDyadicScale k) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [annularInverseDenominator, hl, hu, sub_self, add_zero, one_mul, Real.sqrt_sq hfreq,
    one_div, inv_div]

theorem norm_periodicAnnularInverseMagnitudeSymbol_iterate_axis_fwdDiff_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (j : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single j (1 : ℤ)))^[m] (periodicAnnularInverseMagnitudeSymbol k)) n‖ ≤
        C / periodicDyadicScale k ^ m :=
  norm_periodicDyadicRescaled_iterate_axis_fwdDiff_le isCompact_Icc
    contDiff_annularInverseMagnitudeProfile (fun _ hx =>
      annularInverseMagnitudeProfile_eq_zero_of_large (frequencySq_ge_of_outside_cube hx)) m

private noncomputable def annularMagnitudeProfile (x : Space) : ℝ :=
  frequencySq x * annularInverseMagnitudeProfile x

/-- The terminal velocity detector moves the gradient onto the sampled
    atom. This compactly supported symbol agrees with the gradient magnitude
    divided by the shell scale on the whole analysis band. -/
noncomputable def periodicAnnularMagnitudeSymbol (k : ℤ) (n : WaveVector) : ℝ :=
  annularMagnitudeProfile (fun j => (n j : ℝ) / periodicDyadicScale k)

theorem periodicAnnularMagnitudeSymbol_eq_of_mem {k : ℤ} {n : WaveVector}
    (hn : n ∈ periodicDyadicBandModes k) :
    periodicAnnularMagnitudeSymbol k n = frequencyMagnitude n / periodicDyadicScale k := by
  change frequencySq (fun j => (n j : ℝ) / periodicDyadicScale k) * periodicAnnularInverseMagnitudeSymbol k n = _
  rw [frequencySq_rescaled, periodicAnnularInverseMagnitudeSymbol_eq_of_mem hn]
  have hR := periodicDyadicScale_pos k
  have hn₀ := hR.trans (mem_periodicDyadicBandModes.mp hn).1
  field_simp [hR.ne', hn₀.ne']

theorem norm_periodicAnnularMagnitudeSymbol_iterate_axis_fwdDiff_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (j : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single j (1 : ℤ)))^[m] (periodicAnnularMagnitudeSymbol k)) n‖ ≤
        C / periodicDyadicScale k ^ m :=
  norm_periodicDyadicRescaled_iterate_axis_fwdDiff_le isCompact_Icc
    (contDiff_frequencySq.mul contDiff_annularInverseMagnitudeProfile) (fun x hx => by
      change frequencySq x * annularInverseMagnitudeProfile x = 0
      rw [annularInverseMagnitudeProfile_eq_zero_of_large
        (frequencySq_ge_of_outside_cube hx), mul_zero]) m

private noncomputable def annularNormalizedDerivativeProfile (i : Fin 3) (x : Space) : ℝ :=
  lowerCutoff (frequencySq x) * upperCutoff (frequencySq x) * x i

private theorem contDiff_annularNormalizedDerivativeProfile (i : Fin 3) :
    ContDiff ℝ ∞ (annularNormalizedDerivativeProfile i) := by
  have hl : ContDiff ℝ ∞ (fun x => lowerCutoff (frequencySq x)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_frequencySq).sub contDiff_const)
  have hu : ContDiff ℝ ∞ (fun x => upperCutoff (frequencySq x)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_frequencySq.div_const _))
  exact (hl.mul hu).mul (contDiff_apply ℝ ℝ i)

/-- A compactly supported derivative multiplier agreeing on the entire
    analysis shell with the Fourier component divided by its shell scale. -/
noncomputable def periodicAnnularNormalizedDerivativeSymbol (i : Fin 3) (k : ℤ)
    (n : WaveVector) : ℝ :=
  annularNormalizedDerivativeProfile i (fun j => (n j : ℝ) / periodicDyadicScale k)

theorem periodicAnnularNormalizedDerivativeSymbol_eq_of_mem (i : Fin 3) {k : ℤ} {n : WaveVector}
    (hn : n ∈ periodicDyadicBandModes k) :
    periodicAnnularNormalizedDerivativeSymbol i k n = (n i : ℝ) / periodicDyadicScale k := by
  have hR := periodicDyadicScale_pos k
  have hs := mem_periodicDyadicBandModes.mp hn
  have hlo := (one_le_div hR).mpr hs.1.le
  have hhi := (div_le_iff₀ hR).mpr hs.2.le
  have hfreq : 0 ≤ frequencyMagnitude n / periodicDyadicScale k := zero_le_one.trans hlo
  have hlow : 1 ≤ (frequencyMagnitude n / periodicDyadicScale k) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hlo 2
  have hhigh : (frequencyMagnitude n / periodicDyadicScale k) ^ 2 ≤ 16 := by
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using pow_le_pow_left₀ hfreq hhi 2
  unfold periodicAnnularNormalizedDerivativeSymbol annularNormalizedDerivativeProfile
  rw [frequencySq_rescaled]
  have hl : lowerCutoff ((frequencyMagnitude n / periodicDyadicScale k) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hu : upperCutoff ((frequencyMagnitude n / periodicDyadicScale k) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hl, hu, one_mul, one_mul]

theorem norm_periodicAnnularNormalizedDerivativeSymbol_iterate_axis_fwdDiff_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i j : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single j (1 : ℤ)))^[m] (periodicAnnularNormalizedDerivativeSymbol i k)) n‖ ≤
        C / periodicDyadicScale k ^ m := by
  have h (i : Fin 3) := norm_periodicDyadicRescaled_iterate_axis_fwdDiff_le isCompact_Icc
    (contDiff_annularNormalizedDerivativeProfile i) (fun x hx => by
      have hh : 2 - frequencySq x / 16 ≤ 0 := by linarith only [frequencySq_ge_of_outside_cube hx]
      rw [annularNormalizedDerivativeProfile, upperCutoff, Real.smoothTransition.zero_of_nonpos hh,
        mul_zero, zero_mul]) m
  choose C hC hbound using h
  refine ⟨∑ i : Fin 3, C i, Finset.sum_nonneg (fun i _ => hC i), fun i j k n => ?_⟩
  exact (hbound i j k n).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ i))
    (pow_nonneg (periodicDyadicScale_pos k).le m))

private noncomputable def annularLerayProfile (i j : Fin 3) (x : Space) : ℝ :=
  dyadicAnnularProfile (frequencySq x) *
    ((if i = j then 1 else 0) -
      ((2 * Real.pi) * x i) * ((2 * Real.pi) * x j) / annularInverseDenominator (frequencySq x))

private theorem contDiff_annularLerayProfile (i j : Fin 3) : ContDiff ℝ ∞ (annularLerayProfile i j) := by
  have hlow : ContDiff ℝ ∞ (fun x => lowerCutoff (frequencySq x)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_frequencySq).sub contDiff_const)
  have hden : ContDiff ℝ ∞ (fun x => annularInverseDenominator (frequencySq x)) :=
    contDiff_frequencySq.add (contDiff_const.sub hlow)
  exact (contDiff_dyadicAnnularProfile.comp contDiff_frequencySq).mul
    (contDiff_const.sub (((contDiff_const.mul (contDiff_apply ℝ ℝ i)).mul
      (contDiff_const.mul (contDiff_apply ℝ ℝ j))).div hden
        (fun x => (annularInverseDenominator_pos (frequencySq_nonneg x)).ne')))

private theorem annularLerayProfile_eq_zero_outside_cube (i j : Fin 3) (x : Space)
    (hx : x ∉ Icc (fun _ => -annularInverseRadius) (fun _ => annularInverseRadius)) :
    annularLerayProfile i j x = 0 := by
  have hlarge : 32 ≤ frequencySq x := frequencySq_ge_of_outside_cube hx
  rw [annularLerayProfile, dyadicAnnularProfile_eq_zero_of_sixteen_le (by linarith), zero_mul]

/-- The entries of the Leray multiplier multiplied by the smooth dyadic band. -/
noncomputable def periodicAnnularLeraySymbol (i j : Fin 3) (k : ℤ) (n : WaveVector) : ℝ :=
  annularLerayProfile i j (fun t => (n t : ℝ) / periodicDyadicScale k)

theorem periodicAnnularLeraySymbol_eq (i j : Fin 3) (k : ℤ) (n : WaveVector) :
    periodicAnnularLeraySymbol i j k n =
      periodicDyadicBand k n * ((if i = j then 1 else 0) - (n i : ℝ) * (n j : ℝ) / waveLengthSq n) := by
  let R := periodicDyadicScale k
  let x : Space := fun t => (n t : ℝ) / R
  have hR : 0 < R := periodicDyadicScale_pos k
  have hfreq : frequencySq x = (frequencyMagnitude n / R) ^ 2 := frequencySq_rescaled k n
  have hband : dyadicAnnularProfile (frequencySq x) = periodicDyadicBand k n := by
    rw [hfreq]
    rfl
  change annularLerayProfile i j x = _
  rw [annularLerayProfile, hband]
  by_cases hn : n ∈ periodicDyadicBandModes k
  · have hlo : 1 ≤ frequencySq x := by
      rw [hfreq]
      have hdiv : 1 ≤ frequencyMagnitude n / R :=
        (one_le_div hR).mpr (mem_periodicDyadicBandModes.mp hn).1.le
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hdiv 2
    have hlow : lowerCutoff (frequencySq x) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hden : annularInverseDenominator (frequencySq x) = ((2 * Real.pi) / R) ^ 2 * waveLengthSq n := by
      rw [annularInverseDenominator, hlow, sub_self, add_zero, hfreq, frequencyMagnitude,
        div_pow, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg _), div_pow]
      ring
    have hlen : 0 < waveLengthSq n :=
      waveLengthSq_pos fun hz => periodicDyadicBandModes_zero_notMem k (hz ▸ hn)
    have hratio : ((2 * Real.pi) * x i) * ((2 * Real.pi) * x j) /
        annularInverseDenominator (frequencySq x) = (n i : ℝ) * (n j : ℝ) / waveLengthSq n := by
      rw [hden]
      dsimp only [x]
      field_simp [hR.ne', Real.pi_pos.ne', hlen.ne']
    rw [hratio]
  · rw [periodicDyadicBand_eq_zero_of_notMem hn, zero_mul, zero_mul]

/-- The continuum frequency profile whose lattice samples are the
    gradient-weighted Gaussian and Leray factors of a terminal atom.
    Both the frequency and the modulation are in shell units. -/
noncomputable def terminalGradientGaussianProfile (i j : Fin 3) (q x : Space) : ℝ :=
  annularMagnitudeProfile x * annularLerayProfile i j x * Real.exp (-frequencySq (x - q) / 2)

theorem contDiff_terminalGradientGaussianProfile (i j : Fin 3) (q : Space) :
    ContDiff ℝ ∞ (terminalGradientGaussianProfile i j q) := by
  exact ((contDiff_frequencySq.mul contDiff_annularInverseMagnitudeProfile).mul
    (contDiff_annularLerayProfile i j)).mul
      (((contDiff_frequencySq.comp (contDiff_id.sub contDiff_const)).neg.div_const 2).exp)

theorem terminalGradientGaussianProfile_eq_zero_outside_annulus (i j : Fin 3) (q : Space)
    {x : Space} (h : frequencySq x ≤ 1 ∨ 16 ≤ frequencySq x) : terminalGradientGaussianProfile i j q x = 0 := by
  have hL : annularLerayProfile i j x = 0 := by
    unfold annularLerayProfile
    rcases h with h | h
    · have hz : dyadicAnnularProfile (frequencySq x) = 0 := by
        change Real.sin ((Real.pi / 2) * Real.smoothTransition ((frequencySq x - 1) / 3)) * _ = 0
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Real.sin_zero, zero_mul]
      rw [hz, zero_mul]
    · rw [dyadicAnnularProfile_eq_zero_of_sixteen_le h, zero_mul]
  simp only [terminalGradientGaussianProfile, hL, mul_zero, zero_mul]

private theorem frequencySq_eq_mul_sum_sq (x : Space) :
    frequencySq x = (2 * Real.pi) ^ 2 * (∑ i : Fin 3, (x i) ^ 2) := by
  simp only [frequencySq, mul_pow, Finset.mul_sum]

/-- The continuum terminal atom is supported in its original annulus
    in the shell-rescaled Fourier coordinates. -/
theorem terminalGradientGaussianProfile_eq_zero_of_sq_outside (i j : Fin 3) (q : Space)
    {x : Space} (h : (2 * Real.pi) ^ 2 * (∑ i : Fin 3, (x i) ^ 2) ≤ 1 ∨
      16 ≤ (2 * Real.pi) ^ 2 * (∑ i : Fin 3, (x i) ^ 2)) : terminalGradientGaussianProfile i j q x = 0 :=
  terminalGradientGaussianProfile_eq_zero_outside_annulus i j q (by simpa only [frequencySq_eq_mul_sum_sq] using h)

/-- The smooth atom retains its modulation decay under spatial-frequency
    differentiation, uniformly across its two polarizations. -/
theorem exists_norm_iteratedFDeriv_terminalGradientGaussianProfile_le (m N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i j : Fin 3) (q x : Space),
      ‖iteratedFDeriv ℝ m (terminalGradientGaussianProfile i j q) x‖ ≤
        C / (1 + (2 * Real.pi) * ‖q‖) ^ N := by
  let K := Icc (fun _ : Fin 3 => -annularInverseRadius) (fun _ => annularInverseRadius)
  have hK : IsCompact K := isCompact_Icc
  let f (i j : Fin 3) (x : Space) := annularMagnitudeProfile x * annularLerayProfile i j x
  have hf (i j : Fin 3) : ContDiff ℝ ∞ (f i j) :=
    (contDiff_frequencySq.mul contDiff_annularInverseMagnitudeProfile).mul (contDiff_annularLerayProfile i j)
  have hS (i j : Fin 3) : tsupport (f i j) ⊆ K := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra h
    exact hx (by simp only [f, annularLerayProfile_eq_zero_outside_cube i j x h, mul_zero])
  choose B hB hDeriv using fun i j : Fin 3 =>
    exists_norm_iteratedFDeriv_compactGaussianProfile_le (hf i j) hK (hS i j) m N
  let C := ∑ i : Fin 3, ∑ j : Fin 3, B i j
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB i j
  refine ⟨C, hC, fun i j q x => ?_⟩
  refine (hDeriv i j q x).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (Finset.single_le_sum (fun l _ => hB i l) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun t _ => hB l t) (Finset.mem_univ i))

private theorem sqrt_frequencySq_eq_euclideanNorm (x : Space) :
    Real.sqrt (frequencySq x) = (2 * Real.pi) * ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm x‖ := by
  rw [frequencySq_eq_mul_sum_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm x)), EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
/-- The smooth terminal atom is bounded uniformly over its modulation,
    with any prescribed power of Gaussian modulation decay. -/
theorem abs_terminalGradientGaussianProfile_le_modulation (m : ℕ) (i j : Fin 3) (q x : Space) :
    |terminalGradientGaussianProfile i j q x| ≤
      8 * ((5 : ℝ) ^ m * ((m.factorial : ℝ) * Real.exp 2)) /
        (1 + Real.sqrt ((2 * Real.pi) ^ 2 * (∑ l : Fin 3, (q l) ^ 2))) ^ m := by
  rw [← frequencySq_eq_mul_sum_sq]
  by_cases h : frequencySq x ≤ 1 ∨ 16 ≤ frequencySq x
  · rw [terminalGradientGaussianProfile_eq_zero_outside_annulus i j q h, abs_zero]
    positivity
  push_neg at h
  have hs : 0 < frequencySq x := zero_lt_one.trans h.1
  have hLo : lowerCutoff (frequencySq x) = 1 := Real.smoothTransition.one_of_one_le (by linarith [h.1])
  have hHi : upperCutoff (frequencySq x) = 1 := Real.smoothTransition.one_of_one_le (by linarith [h.2])
  have hDen : annularInverseDenominator (frequencySq x) = frequencySq x := by
    simp only [annularInverseDenominator, hLo, sub_self, add_zero]
  have hRadius : Real.sqrt (frequencySq x) ≤ 4 := by
    simpa only [show Real.sqrt (16 : ℝ) = 4 by norm_num] using Real.sqrt_le_sqrt h.2.le
  have hMag : |annularMagnitudeProfile x| ≤ 4 := by
    have hm : annularMagnitudeProfile x = Real.sqrt (frequencySq x) := by
      rw [annularMagnitudeProfile, annularInverseMagnitudeProfile, hLo, hHi, hDen, mul_one, mul_one_div,
        div_eq_iff (Real.sqrt_pos.mpr hs).ne']
      rw [← pow_two, Real.sq_sqrt hs.le]
    rw [hm, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hRadius
  have hCoordinate (i : Fin 3) : |(2 * Real.pi) * x i| ≤ Real.sqrt (frequencySq x) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hs.le]
    exact Finset.single_le_sum (fun l _ => sq_nonneg ((2 * Real.pi) * x l)) (Finset.mem_univ i)
  have hRatio : |((2 * Real.pi) * x i) * ((2 * Real.pi) * x j) / frequencySq x| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs, abs_mul]
    exact (mul_le_mul (hCoordinate i) (hCoordinate j) (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (by rw [← pow_two, Real.sq_sqrt hs.le])
  have hBand : |dyadicAnnularProfile (frequencySq x)| ≤ 1 := by
    rw [dyadicAnnularProfile, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hL : |annularLerayProfile i j x| ≤ 2 := by
    rw [annularLerayProfile, hDen, abs_mul]
    have hb : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have hd := (abs_sub _ _).trans (add_le_add hb hRatio)
    exact (mul_le_mul hBand hd (abs_nonneg _) zero_le_one).trans_eq (by ring)
  let u := Real.sqrt (frequencySq q)
  let v := Real.sqrt (frequencySq (x - q))
  have htriangle : u ≤ Real.sqrt (frequencySq x) + v := by
    simp only [u, v, sqrt_frequencySq_eq_euclideanNorm, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht : (EuclideanSpace.equiv (Fin 3) ℝ).symm q =
        (EuclideanSpace.equiv (Fin 3) ℝ).symm x - (EuclideanSpace.equiv (Fin 3) ℝ).symm (x - q) := by
      rw [← map_sub]
      abel
    conv_lhs => rw [ht]
    exact norm_sub_le _ _
  have hden : 1 + u ≤ 5 * (1 + v) := by linarith only [htriangle, hRadius, Real.sqrt_nonneg (frequencySq (x - q))]
  have hGaussian : Real.exp (-frequencySq (x - q) / 2) ≤
      (5 : ℝ) ^ m * ((m.factorial : ℝ) * Real.exp 2) / (1 + u) ^ m := by
    rw [show frequencySq (x - q) = v ^ 2 by dsimp only [v]; rw [Real.sq_sqrt (frequencySq_nonneg _)] ]
    have hh := exp_neg_sq_half_le_div_one_add_pow (Real.sqrt_nonneg (frequencySq (x - q))) m
    refine hh.trans ((div_le_div_iff₀ (pow_pos (by positivity [show 0 ≤ v from Real.sqrt_nonneg _]) _)
      (pow_pos (by positivity [show 0 ≤ u from Real.sqrt_nonneg _]) _)).mpr ?_)
    have hp := pow_le_pow_left₀ (by positivity [show 0 ≤ u from Real.sqrt_nonneg _]) hden m
    rw [mul_pow] at hp
    exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (m.factorial : ℝ) * Real.exp 2)).trans_eq (by ring)
  unfold terminalGradientGaussianProfile
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_mul (mul_le_mul hMag hL (abs_nonneg _) (by norm_num)) hGaussian (Real.exp_nonneg _) (by norm_num)).trans_eq ?_
  ring

set_option maxHeartbeats 1800000 in
/-- Each continuum terminal atom is transverse at every continuous
    frequency. The discrete sample identity preserves this same Leray factor. -/
theorem sum_mul_terminalGradientGaussianProfile_eq_zero (j : Fin 3) (q x : Space) :
    (∑ i : Fin 3, x i * terminalGradientGaussianProfile i j q x) = 0 := by
  classical
  by_cases h : frequencySq x ≤ 1
  · simp only [terminalGradientGaussianProfile_eq_zero_outside_annulus _ j q (Or.inl h), mul_zero,
      Finset.sum_const_zero]
  have hs : 0 < frequencySq x := zero_lt_one.trans (lt_of_not_ge h)
  have hLow : lowerCutoff (frequencySq x) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hDen : annularInverseDenominator (frequencySq x) = frequencySq x := by
    simp only [annularInverseDenominator, hLow, sub_self, add_zero]
  have hProject : (∑ i : Fin 3, x i * ((if i = j then 1 else 0) -
        ((2 * Real.pi) * x i) * ((2 * Real.pi) * x j) / frequencySq x)) = 0 := by
    calc
      _ = x j - (2 * Real.pi) ^ 2 * (∑ i : Fin 3, (x i) ^ 2) * x j / frequencySq x := by
        simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, ← mul_div_assoc, ← Finset.sum_div]
        congr 2
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← frequencySq_eq_mul_sum_sq, mul_comm (frequencySq x), mul_div_cancel_right₀ _ hs.ne', sub_self]
  calc
    _ = (annularMagnitudeProfile x * dyadicAnnularProfile (frequencySq x) * Real.exp (-frequencySq (x - q) / 2)) *
        (∑ i : Fin 3, x i * ((if i = j then 1 else 0) -
          ((2 * Real.pi) * x i) * ((2 * Real.pi) * x j) / frequencySq x)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [terminalGradientGaussianProfile, annularLerayProfile, hDen]
        ring
    _ = _ := by rw [hProject, mul_zero]

theorem hasCompactSupport_terminalGradientGaussianProfile (i j : Fin 3) (q : Space) :
    HasCompactSupport (terminalGradientGaussianProfile i j q) := by
  have hbox : IsCompact (Icc (fun _ : Fin 3 => -annularInverseRadius) (fun _ => annularInverseRadius)) :=
    isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_Icc)
  intro x hx
  by_contra h
  exact hx (terminalGradientGaussianProfile_eq_zero_outside_annulus i j q
    (Or.inr ((by norm_num : (16 : ℝ) ≤ 32).trans (frequencySq_ge_of_outside_cube h))))

theorem norm_le_of_mem_tsupport_terminalGradientGaussianProfile (i j : Fin 3) (q : Space)
    {x : Space} (hx : x ∈ tsupport (terminalGradientGaussianProfile i j q)) : ‖x‖ ≤ 6 / (2 * Real.pi) := by
  have hsubset : tsupport (terminalGradientGaussianProfile i j q) ⊆
      Icc (fun _ => -annularInverseRadius) (fun _ => annularInverseRadius) := by
    apply closure_minimal _ isClosed_Icc
    intro y hy
    by_contra hr
    exact hy (terminalGradientGaussianProfile_eq_zero_outside_annulus i j q
      (Or.inr ((by norm_num : (16 : ℝ) ≤ 32).trans (frequencySq_ge_of_outside_cube hr))))
  obtain ⟨hl, hu⟩ := hsubset hx
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact abs_le.mpr ⟨hl i, hu i⟩

theorem terminalGradientGaussianProfile_sample (i j : Fin 3) (k : ℤ) (n q : WaveVector)
    (hn : n ∈ periodicDyadicBandModes k) :
    terminalGradientGaussianProfile i j (fun l => (q l : ℝ) / periodicDyadicScale k)
        (fun l => (n l : ℝ) / periodicDyadicScale k) =
      (frequencyMagnitude n / periodicDyadicScale k) * periodicAnnularLeraySymbol i j k n *
        periodicGaussianProfile (periodicDyadicScale k) (n - q) := by
  have hd : (fun l => (n l : ℝ) / periodicDyadicScale k) - (fun l => (q l : ℝ) / periodicDyadicScale k) =
      fun l => ((n - q) l : ℝ) / periodicDyadicScale k := by
    funext l
    simp only [Pi.sub_apply, Int.cast_sub, sub_div]
  change periodicAnnularMagnitudeSymbol k n * periodicAnnularLeraySymbol i j k n *
    Real.exp (-frequencySq ((fun l => (n l : ℝ) / periodicDyadicScale k) -
      (fun l => (q l : ℝ) / periodicDyadicScale k)) / 2) = _
  rw [periodicAnnularMagnitudeSymbol_eq_of_mem hn, hd, frequencySq_rescaled]
  rfl

theorem terminalGradientGaussianProfile_sample_eq_zero_of_notMem (i j : Fin 3) (k : ℤ) (n q : WaveVector)
    (hn : n ∉ periodicDyadicBandModes k) :
    terminalGradientGaussianProfile i j (fun l => (q l : ℝ) / periodicDyadicScale k)
        (fun l => (n l : ℝ) / periodicDyadicScale k) = 0 := by
  have hR := periodicDyadicScale_pos k
  have h : ¬ (periodicDyadicScale k < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * periodicDyadicScale k) :=
    fun hs => hn (mem_periodicDyadicBandModes.mpr hs)
  apply terminalGradientGaussianProfile_eq_zero_outside_annulus
  rw [frequencySq_rescaled]
  by_cases hlow : frequencyMagnitude n ≤ periodicDyadicScale k
  · left
    simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg (frequencyMagnitude_nonneg n) hR.le)
      ((div_le_one hR).mpr hlow) 2
  · right
    have hs : 4 * periodicDyadicScale k ≤ frequencyMagnitude n :=
      le_of_not_gt (fun hs => h ⟨lt_of_not_ge hlow, hs⟩)
    have hs' : 4 ≤ frequencyMagnitude n / periodicDyadicScale k := (le_div_iff₀ hR).mpr hs
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hs' 2

theorem periodicAnnularLeraySymbol_apply (i : Fin 3) (k : ℤ) (n : WaveVector) (e : ComplexVelocity) :
    (∑ j : Fin 3, (periodicAnnularLeraySymbol i j k n : ℂ) * e j) =
      (periodicDyadicBand k n : ℂ) * lerayMode n e i := by
  have hcast (j : Fin 3) : (periodicAnnularLeraySymbol i j k n : ℂ) =
      (periodicDyadicBand k n : ℂ) * ((if i = j then 1 else 0) -
        (n i : ℂ) * (n j : ℂ) / (waveLengthSq n : ℂ)) := by
    rw [periodicAnnularLeraySymbol_eq]
    split_ifs <;> push_cast <;> rfl
  have hproj : (∑ j : Fin 3, ((n i : ℂ) * (n j : ℂ) / (waveLengthSq n : ℂ)) * e j) =
      (waveDot n e / (waveLengthSq n : ℂ)) * (n i : ℂ) := by
    rw [waveDot, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hcast, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, hproj, lerayMode,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, complexWave]
  congr 1
  simp

theorem norm_periodicAnnularLeraySymbol_weighted_iterate_axis_fwdDiff_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : Option (Fin 3)) (i j l : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[m] (fun a : WaveVector =>
        p.elim (1 : ℝ) (fun t => (a t : ℝ) / periodicDyadicScale k) * periodicAnnularLeraySymbol i j k a)) n‖ ≤
          C / periodicDyadicScale k ^ m := by
  let P (p : Option (Fin 3)) (i j : Fin 3) (x : Space) :=
    p.elim (1 : ℝ) (fun t => x t) * annularLerayProfile i j x
  have hsmooth (p : Option (Fin 3)) (i j : Fin 3) : ContDiff ℝ ∞ (P p i j) := by
    apply ContDiff.mul _ (contDiff_annularLerayProfile i j)
    cases p with
    | none => exact contDiff_const
    | some t => exact contDiff_apply ℝ ℝ t
  have hzero (p : Option (Fin 3)) (i j : Fin 3) (x : Space)
      (hx : x ∉ Icc (fun _ => -annularInverseRadius) (fun _ => annularInverseRadius)) : P p i j x = 0 := by
    simp only [P, annularLerayProfile_eq_zero_outside_cube i j x hx, mul_zero]
  have hexists (pij : Option (Fin 3) × Fin 3 × Fin 3) :=
    norm_periodicDyadicRescaled_iterate_axis_fwdDiff_le isCompact_Icc
      (hsmooth pij.1 pij.2.1 pij.2.2) (hzero pij.1 pij.2.1 pij.2.2) m
  choose B hB hdiff using hexists
  refine ⟨∑ pij : Option (Fin 3) × Fin 3 × Fin 3, B pij, Finset.sum_nonneg (fun pij _ => hB pij),
    fun p i j l k n => ?_⟩
  exact (hdiff (p, i, j) l k n).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun t _ => hB t) (Finset.mem_univ (p, i, j))) (pow_nonneg (periodicDyadicScale_pos k).le m))

theorem norm_periodicAnnularLeraySymbol_iterate_axis_fwdDiff_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i j l : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[m] (periodicAnnularLeraySymbol i j k)) n‖ ≤
        C / periodicDyadicScale k ^ m := by
  obtain ⟨C, hC, h⟩ := norm_periodicAnnularLeraySymbol_weighted_iterate_axis_fwdDiff_le m
  exact ⟨C, hC, fun i j l k n => by simpa only [Option.elim, one_mul] using h none i j l k n⟩

theorem periodicAnnularInverseSymbol_eq_of_mem (i : Fin 3) {k : ℤ} {n : WaveVector}
    (hn : n ∈ periodicDyadicBandModes k) : periodicAnnularInverseSymbol i k n =
      periodicDyadicScale k * (n i : ℝ) / ((2 * Real.pi) * waveLengthSq n) := by
  have hR := periodicDyadicScale_pos k
  have hs := mem_periodicDyadicBandModes.mp hn
  have hlo := (one_le_div hR).mpr hs.1.le
  have hhi := (div_le_iff₀ hR).mpr hs.2.le
  have hz : n ≠ 0 := fun h => periodicDyadicBandModes_zero_notMem k (h ▸ hn)
  have hlo' : 1 ≤ frequencySq (fun j => (n j : ℝ) / periodicDyadicScale k) := by
    rw [frequencySq_rescaled]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hlo 2
  have hhi' : frequencySq (fun j => (n j : ℝ) / periodicDyadicScale k) ≤ 16 := by
    rw [frequencySq_rescaled]
    calc
      _ ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg (frequencyMagnitude_nonneg n) hR.le) hhi 2
      _ = _ := by norm_num
  rw [periodicAnnularInverseSymbol, annularInverseProfile_eq_div i hlo' hhi',
    frequencySq_rescaled, frequencyMagnitude, div_pow, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg _)]
  field_simp [hR.ne', Real.pi_ne_zero, (waveLengthSq_pos hz).ne']

/-- The inverse derivative acting on the shell signal before packet analysis. -/
noncomputable def periodicAnnularInverse (i : Fin 3) (k : ℤ) : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  (-Complex.I) • periodicFourierBandCLM (periodicAnnularInverseModes k) (periodicAnnularInverseSymbol i k)

/-- The three annular inverse derivatives reconstruct a scale-weighted shell. -/
theorem periodicDyadicBand_eq_sum_annularInverse (k : ℤ) (E : Finset WaveVector)
    (hE : periodicDyadicBandModes k ⊆ E) (f : PeriodicSignalL2) :
    let P := periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k)
    (periodicDyadicScale k : ℂ) • P f =
      ∑ i : Fin 3, periodicAnnularInverse i k (P (periodicSpectralDerivative E i f)) := by
  intro P
  apply UnitAddTorus.mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
  change periodicModeFunctional n ((periodicDyadicScale k : ℂ) • P f) =
    periodicModeFunctional n (∑ i : Fin 3, periodicAnnularInverse i k (P (periodicSpectralDerivative E i f)))
  rw [map_smul, map_sum]
  simp only [periodicAnnularInverse, ContinuousLinearMap.smul_apply, periodicFourierBandCLM_apply,
    map_smul, smul_eq_mul, periodicModeFunctional_apply, P, mFourierCoeff_periodicFourierBand]
  by_cases hn : n ∈ periodicDyadicBandModes k
  · have hz : n ≠ 0 := fun h => periodicDyadicBandModes_zero_notMem k (h ▸ hn)
    have hsum : (∑ i : Fin 3, (n i : ℂ) ^ 2) = (waveLengthSq n : ℂ) := by
      simp [waveLengthSq]
    have hm := periodicDyadicBandModes_subset_annularInverseModes k hn
    have hD (i : Fin 3) : UnitAddTorus.mFourierCoeff (periodicSpectralDerivative E i f) n =
        (frequencyUnit * (n i : ℂ)) * UnitAddTorus.mFourierCoeff f n := by
      rw [periodicSpectralDerivative_apply, mFourierCoeff_periodicModeSynthesis, if_pos (hE hn)]
    simp only [if_pos hn, if_pos hm, periodicAnnularInverseSymbol_eq_of_mem _ hn, hD,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    let d : ℂ := (periodicDyadicScale k : ℂ) * ((periodicDyadicBand k n : ℂ) * UnitAddTorus.mFourierCoeff f n)
    have hterm (i : Fin 3) : (-Complex.I) *
        (((periodicDyadicScale k : ℂ) * (n i : ℂ) / (2 * (Real.pi : ℂ) * (waveLengthSq n : ℂ))) *
          ((periodicDyadicBand k n : ℂ) * (frequencyUnit * (n i : ℂ) * UnitAddTorus.mFourierCoeff f n))) =
        (d / (waveLengthSq n : ℂ)) * (n i : ℂ) ^ 2 := by
      unfold frequencyUnit d
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr (waveLengthSq_pos hz).ne']
      simp [Complex.I_sq]
    simp only [hterm, ← Finset.mul_sum, hsum, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (waveLengthSq_pos hz).ne'), d]
  · simp [hn]

/-- The Gaussian packet kernel of the real inverse symbol. The factor `-I`
    in the inverse derivative has unit norm. -/
noncomputable def periodicAnnularInverseKernel (i : Fin 3) (k : ℤ) (z w : PacketTorus × WaveVector) : ℂ :=
  let g := periodicGaussianWindow (periodicDyadicScale k)
  let S := periodicAnnularInverseModes k
  periodicPacketKernel g g S S (fun _ => 1) (periodicAnnularInverseSymbol i k) z w

private theorem annularInverse_amplitude_fwdDiff_l1_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i j : Fin 3) {k : ℤ}, 0 ≤ k → ∀ v w : WaveVector,
      let g := periodicGaussianWindow (periodicDyadicScale k)
      let S := periodicAnnularInverseModes k
      (∑' n, ‖((fwdDiff (Pi.single j (1 : ℤ)))^[m] (periodicPacketFourierAmplitude
        g g S S (fun _ => 1) (periodicAnnularInverseSymbol i k) v w)) n‖) ≤ C / periodicDyadicScale k ^ m := by
  have hone (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single i (1 : ℤ)))^[m] (fun _ : WaveVector => (1 : ℝ))) n‖ ≤
        C / periodicDyadicScale k ^ m := by
    cases m with
    | zero => exact ⟨1, zero_le_one, fun i k n => by simp⟩
    | succ m =>
      refine ⟨0, le_rfl, fun i k n => ?_⟩
      rw [Function.iterate_succ_apply]
      have hz : fwdDiff (Pi.single i (1 : ℤ)) (fun _ : WaveVector => (1 : ℝ)) = 0 := by
        funext n
        simp [fwdDiff]
      rw [hz]
      have key (m : ℕ) : (fwdDiff (Pi.single i (1 : ℤ)))^[m] (0 : WaveVector → ℝ) = 0 := by
        induction m with
        | zero => rfl
        | succ m hm => rw [Function.iterate_succ_apply', hm]; ext n; simp [fwdDiff]
      rw [key]
      simp
  have hexists (i : Fin 3) := periodicGaussianKernel_amplitude_fwdDiff_l1_le m
    periodicAnnularInverseModes periodicAnnularInverseModes (fun _ _ => 1) (periodicAnnularInverseSymbol i)
    (show 0 ≤ annularInverseRadius by unfold annularInverseRadius; positivity) (fun _ => Finset.Subset.rfl)
    (fun {l k} hlk n hn => by
      rw [one_mul]
      exact periodicAnnularInverseSymbol_eq_zero_of_notMem i
        (fun h => hn (Finset.mem_inter.mpr ⟨periodicAnnularInverseModes_mono hlk h, h⟩))) hone
    (fun m => by
      obtain ⟨C, hC, h⟩ := norm_periodicAnnularInverseSymbol_iterate_axis_fwdDiff_le m
      exact ⟨C, hC, h i⟩)
  choose C hC h using hexists
  refine ⟨∑ i : Fin 3, C i, Finset.sum_nonneg (fun i _ => hC i), fun i j {k} hk v w => ?_⟩
  exact (h i hk (le_refl k) j v w).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun t _ => hC t) (Finset.mem_univ i)) (pow_nonneg (periodicDyadicScale_pos k).le m))

private theorem norm_periodicAnnularInverseKernel_le_spatial (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i j : Fin 3) {k : ℤ}, 0 ≤ k → ∀ z w : PacketTorus × WaveVector,
      ‖periodicAnnularInverseKernel i k z w‖ ≤ (2 : ℝ) ^ m * C /
        (1 + periodicDyadicScale k * ‖(z.1 - w.1) j‖) ^ m := by
  obtain ⟨C₀, hC₀, h₀⟩ := annularInverse_amplitude_fwdDiff_l1_le 0
  obtain ⟨Cₘ, _, hₘ⟩ := annularInverse_amplitude_fwdDiff_l1_le m
  refine ⟨max C₀ Cₘ, hC₀.trans (le_max_left _ _), fun i j {k} hk z w => ?_⟩
  let g := periodicGaussianWindow (periodicDyadicScale k)
  let S := periodicAnnularInverseModes k
  have hbase := norm_periodicPacketKernel_mul_coordinate_pow_le g g S S
    (fun _ => 1) (periodicAnnularInverseSymbol i k) z w j 0
  simp only [pow_zero, one_mul] at hbase
  have hzero : ‖periodicAnnularInverseKernel i k z w‖ ≤ C₀ := hbase.trans (by
    simpa only [pow_zero, div_one] using h₀ i j hk z.2 w.2)
  refine norm_periodicPacketKernel_le_of_axis_difference_bound g g S S _ _ z w j m
    (periodicDyadicScale_pos k) (hzero.trans (le_max_left C₀ Cₘ)) ?_
  exact (hₘ i j hk z.2 w.2).trans (div_le_div_of_nonneg_right (le_max_right C₀ Cₘ)
    (pow_nonneg (periodicDyadicScale_pos k).le _))

private theorem norm_periodicAnnularInverseKernel_le_frequency (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) {k : ℤ}, 0 ≤ k → ∀ z w : PacketTorus × WaveVector,
      ‖periodicAnnularInverseKernel i k z w‖ ≤
        C / (1 + frequencyMagnitude (z.2 - w.2) / periodicDyadicScale k) ^ N := by
  obtain ⟨M, _, hM⟩ := norm_periodicAnnularInverseSymbol_iterate_axis_fwdDiff_le 0
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let D := (2 * annularInverseRadius + 3) ^ 3
  have hA : 0 ≤ annularInverseRadius := by unfold annularInverseRadius; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨B * D * periodicGaussianDecayConstant N ^ 2, by positivity, fun i {k} hk z w => ?_⟩
  let R := periodicDyadicScale k
  let g := periodicGaussianWindow R
  let S := periodicAnnularInverseModes k
  let p (n : WaveVector) := periodicAnnularInverseSymbol i k n / B
  have hR := periodicDyadicScale_pos k
  have hR₁ : 1 ≤ R := by
    simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  have hcard : ((S ∩ S).card : ℝ) ≤ D * R ^ 3 := by
    simpa only [Finset.inter_self, Nat.add_zero, Nat.cast_zero, mul_zero, add_zero] using
      card_enlarged_waveBox_le 0 hA hR₁
  have hp (n : WaveVector) : |p n| ≤ 1 := by
    dsimp only [p]
    rw [abs_div, abs_of_pos hB, div_le_one hB]
    have hm : |periodicAnnularInverseSymbol i k n| ≤ M := by
      simpa only [Function.iterate_zero_apply, pow_zero, div_one, Real.norm_eq_abs] using hM i 0 k n
    exact hm.trans (le_max_left _ _)
  have hK := norm_periodicGaussianPacketKernel_le S S (fun _ => 1) p z w N hR le_rfl
    (show 0 < (1 : ℝ) from zero_lt_one) (by rw [one_mul]) hD
    (fun _ _ => by norm_num) (fun n _ => hp n) hcard
  have hscale : periodicAnnularInverseKernel i k z w =
      (B : ℂ) * periodicPacketKernel g g S S (fun _ => 1) p z w := by
    unfold periodicAnnularInverseKernel
    rw [periodicPacketKernel_eq_sum, periodicPacketKernel_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [p, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hB.ne']; rfl
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  calc
    _ ≤ B * ((D * periodicGaussianDecayConstant N ^ 2 * (1 * Real.sqrt 1)) /
        (1 + frequencyMagnitude (z.2 - w.2) / R) ^ N) := mul_le_mul_of_nonneg_left hK hB.le
    _ = _ := by simp [R, mul_div_assoc, mul_assoc]

/-- The inverse-gradient kernels have scale-uniform decay at every polynomial
    order in the same phase-space distance as the Gaussian frame. -/
theorem norm_periodicAnnularInverseKernel_le_distance (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) {k : ℤ}, 0 ≤ k → ∀ z w : PacketTorus × WaveVector,
      ‖periodicAnnularInverseKernel i k z w‖ ≤
        C / (1 + periodicPacketDistance (periodicDyadicScale k) z w) ^ N := by
  obtain ⟨Cs, hCs, hspace⟩ := norm_periodicAnnularInverseKernel_le_spatial (N * 2)
  obtain ⟨Cf, _, hfreq⟩ := norm_periodicAnnularInverseKernel_le_frequency (N * 2)
  let A := (2 : ℝ) ^ (N * 2) * Cs
  have hA : 0 ≤ A := mul_nonneg (by positivity) hCs
  refine ⟨Real.sqrt (A * Cf), Real.sqrt_nonneg _, fun i {k} hk z w => ?_⟩
  let x := z.1 - w.1
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun j => ‖x j‖) Finset.univ_nonempty
  have hmax : ‖x‖ = ‖x j‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (x j))).mpr (fun t => hj t (Finset.mem_univ t))) (norm_le_pi_norm x j)
  have hR := (periodicDyadicScale_pos k).le
  have h := le_inverse_add_pow_of_le_each N (norm_nonneg _) (mul_nonneg hR (norm_nonneg (x j)))
    (div_nonneg (frequencyMagnitude_nonneg (z.2 - w.2)) hR) hA (hspace i j hk z w) (hfreq i hk z w)
  change ‖periodicAnnularInverseKernel i k z w‖ ≤
    Real.sqrt (A * Cf) / (1 + (periodicDyadicScale k * ‖x‖ + frequencyMagnitude (z.2 - w.2) / periodicDyadicScale k)) ^ N
  simpa only [hmax, ← add_assoc] using h

/-- The annular inverse kernels have uniform Schur bounds and polynomially
    small row and column integrals outside a phase-space ball. -/
theorem lintegral_periodicAnnularInverseKernel_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) {k : ℤ}, 0 ≤ k → ∀ z : PacketTorus × WaveVector,
      (∫⁻ w, ‖periodicAnnularInverseKernel i k z w‖ₑ ∂periodicPacketMeasure) ≤ ENNReal.ofReal C ∧
      (∫⁻ w, ‖periodicAnnularInverseKernel i k w z‖ₑ ∂periodicPacketMeasure) ≤ ENNReal.ofReal C ∧
      ∀ {L : ℝ}, 0 < L →
        (∫⁻ w in {w | L ≤ periodicPacketDistance (periodicDyadicScale k) z w},
          ‖periodicAnnularInverseKernel i k z w‖ₑ ∂periodicPacketMeasure) ≤ ENNReal.ofReal (C / L ^ m) ∧
        (∫⁻ w in {w | L ≤ periodicPacketDistance (periodicDyadicScale k) z w},
          ‖periodicAnnularInverseKernel i k w z‖ₑ ∂periodicPacketMeasure) ≤ ENNReal.ofReal (C / L ^ m) := by
  obtain ⟨A, hA, hvol⟩ := lintegral_periodicPacketDistance_inverse_pow m
  obtain ⟨C₀, hC₀, h₀⟩ := norm_periodicAnnularInverseKernel_le_distance 8
  obtain ⟨Cₘ, _, hₘ⟩ := norm_periodicAnnularInverseKernel_le_distance (m + 8)
  let C := max C₀ Cₘ
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨C * A, mul_nonneg hC hA, fun i {k} hk z => ?_⟩
  let R := periodicDyadicScale k
  let d := periodicPacketDistance R z
  have hR : 1 ≤ R := by simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  obtain ⟨hvolAll, hvolTail⟩ := hvol hR z
  have hmajor (N : ℕ) : Measurable (fun w => ENNReal.ofReal (1 / (1 + d w) ^ N)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div
      ((measurable_const.add (measurable_periodicPacketDistance_right _ _)).pow_const _))
  have hbound {μ : Measure (PacketTorus × WaveVector)} (f : PacketTorus × WaveVector → ℂ)
      (N : ℕ) {B : ℝ} (hB : (∫⁻ w, ENNReal.ofReal (1 / (1 + d w) ^ N) ∂μ) ≤ ENNReal.ofReal B)
      (hf : ∀ w, ‖f w‖ ≤ C / (1 + d w) ^ N) :
      (∫⁻ w, ‖f w‖ₑ ∂μ) ≤ ENNReal.ofReal (C * B) := by
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal C * ENNReal.ofReal (1 / (1 + d w) ^ N) ∂μ := by
        apply lintegral_mono
        intro w
        change ‖f w‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal (1 / (1 + d w) ^ N)
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hC, mul_one_div]
        exact ENNReal.ofReal_le_ofReal (hf w)
      _ = ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (1 / (1 + d w) ^ N) ∂μ := lintegral_const_mul _ (hmajor N)
      _ ≤ _ := by rw [ENNReal.ofReal_mul hC]; exact mul_le_mul_right hB _
  have hrow (N : ℕ) {B : ℝ} (hBC : B ≤ C)
      (hK : ∀ z w, ‖periodicAnnularInverseKernel i k z w‖ ≤ B / (1 + periodicPacketDistance R z w) ^ N)
      (w : PacketTorus × WaveVector) : ‖periodicAnnularInverseKernel i k z w‖ ≤ C / (1 + d w) ^ N :=
    (hK z w).trans (div_le_div_of_nonneg_right hBC
      (pow_nonneg (add_nonneg zero_le_one (periodicPacketDistance_nonneg (zero_le_one.trans hR) z w)) _))
  have hcol (N : ℕ) {B : ℝ} (hBC : B ≤ C)
      (hK : ∀ z w, ‖periodicAnnularInverseKernel i k z w‖ ≤ B / (1 + periodicPacketDistance R z w) ^ N)
      (w : PacketTorus × WaveVector) : ‖periodicAnnularInverseKernel i k w z‖ ≤ C / (1 + d w) ^ N := by
    have h := hK w z
    rw [periodicPacketDistance_comm R w z] at h
    exact h.trans (div_le_div_of_nonneg_right hBC
      (pow_nonneg (add_nonneg zero_le_one (periodicPacketDistance_nonneg (zero_le_one.trans hR) z w)) _))
  refine ⟨hbound _ 8 hvolAll (hrow 8 (le_max_left _ _) (h₀ i hk)),
    hbound _ 8 hvolAll (hcol 8 (le_max_left _ _) (h₀ i hk)), ?_⟩
  intro L hL
  constructor
  · simpa only [mul_div_assoc] using hbound _ (m + 8) (hvolTail hL) (hrow _ (le_max_right _ _) (hₘ i hk))
  · simpa only [mul_div_assoc] using hbound _ (m + 8) (hvolTail hL) (hcol _ (le_max_right _ _) (hₘ i hk))

/-- Under centered Gaussian analysis, the real part of the inverse symbol
    acts by the packet kernel. The complex derivative contributes `-I`. -/
theorem centeredPeriodicPacketTransform_annularInverse_eq_integral (i : Fin 3) (k : ℤ)
    (f : PeriodicSignalL2) (z : PacketTorus × WaveVector) :
    let g := periodicGaussianWindow (periodicDyadicScale k)
    let F (w : PacketTorus × WaveVector) :=
      periodicAnnularInverseKernel i k z w * centeredPeriodicPacketTransform g f w
    Integrable F periodicPacketMeasure ∧
      centeredPeriodicPacketTransform g (periodicAnnularInverse i k f) z =
        -Complex.I * ∫ w, F w ∂periodicPacketMeasure := by
  intro g F
  let S := periodicAnnularInverseModes k
  let p := periodicAnnularInverseSymbol i k
  let b := periodicBandedPacketAtom g S p z
  let V := periodicPacketIsometry g (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
  have hb (a : PeriodicSignalL2) :
      periodicFourierBand S p (periodicFourierBand S (fun _ => 1) a) = periodicFourierBand S p a := by
    apply UnitAddTorus.mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp only [UnitAddTorus.mFourierBasis_repr, mFourierCoeff_periodicFourierBand]
    split_ifs <;> simp
  have hkernel (w : PacketTorus × WaveVector) :
      periodicAnnularInverseKernel i k z w = ⟪b, periodicContinuousSignal (centeredPeriodicPacketAtom g w)⟫_ℂ := by
    change ⟪periodicFourierBand S (fun _ => 1) (periodicContinuousSignal (centeredPeriodicPacketAtom g z)),
      periodicFourierBand S p (periodicContinuousSignal (centeredPeriodicPacketAtom g w))⟫_ℂ = _
    rw [← periodicFourierBand_inner_swap, hb]
    rfl
  have hpair : (fun w => ⟪V b w, V f w⟫_ℂ) =ᶠ[ae periodicPacketMeasure] F := by
    filter_upwards [coeFn_periodicPacketIsometry g _ b, coeFn_periodicPacketIsometry g _ f] with w hw₁ hw₂
    let χ := UnitAddTorus.mFourier w.2 w.1
    have hχ : (starRingEnd ℂ) χ * χ = 1 := by
      change (starRingEnd ℂ) (UnitAddTorus.mFourier w.2 w.1) * UnitAddTorus.mFourier w.2 w.1 = 1
      rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, neg_add_cancel]
      simp [UnitAddTorus.mFourier_zero]
    have hcov : (starRingEnd ℂ) (periodicPacketTransform g b w) * periodicPacketTransform g f w =
        (starRingEnd ℂ) (centeredPeriodicPacketTransform g b w) * centeredPeriodicPacketTransform g f w := by
      change _ = (starRingEnd ℂ) (χ * periodicPacketTransform g b w) * (χ * periodicPacketTransform g f w)
      rw [map_mul]
      calc
        _ = ((starRingEnd ℂ) χ * χ) * ((starRingEnd ℂ) (periodicPacketTransform g b w) *
            periodicPacketTransform g f w) := by rw [hχ, one_mul]
        _ = _ := by ring
    rw [RCLike.inner_apply', show V b w = _ from hw₁, show V f w = _ from hw₂, hcov,
      centeredPeriodicPacketTransform_eq_inner_atom, inner_conj_symm]
    exact congrArg (fun c => c * centeredPeriodicPacketTransform g f w) (hkernel w).symm
  refine ⟨(L2.integrable_inner (V b) (V f)).congr hpair, ?_⟩
  simp only [periodicAnnularInverse, ContinuousLinearMap.smul_apply, periodicFourierBandCLM_apply]
  rw [show centeredPeriodicPacketTransform g ((-Complex.I) • periodicFourierBand S p f) z =
      -Complex.I * centeredPeriodicPacketTransform g (periodicFourierBand S p f) z by
    rw [centeredPeriodicPacketTransform_eq_inner_atom, inner_smul_right, ← centeredPeriodicPacketTransform_eq_inner_atom]]
  rw [centeredPeriodicPacketTransform_band_eq_inner_atom]
  change -Complex.I * ⟪b, f⟫_ℂ = _
  rw [← V.inner_map_map b f, L2.inner_def]
  exact congrArg (fun c : ℂ => -Complex.I * c) (integral_congr_ae hpair)

end NavierStokes
