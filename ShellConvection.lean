import FourierHigherTime
import GradientPlancherel

/-!
# Fixed-output convection and the high-input tail

In the conservative form the derivative is on the output. A fixed output
therefore sees only comparable sufficiently high inputs. Cauchy–Schwarz
controls the pairing by their Fourier energies, and the two input derivatives
give the inverse-square bound for the high-input tail.
-/

open Set
open scoped ContDiff

namespace NavierStokes

theorem frequencyMagnitude_nonneg (k : WaveVector) : 0 ≤ frequencyMagnitude k :=
  mul_nonneg (by positivity) (Real.sqrt_nonneg _)

@[simp] theorem frequencyMagnitude_neg (k : WaveVector) : frequencyMagnitude (-k) = frequencyMagnitude k := by
  simp only [frequencyMagnitude, waveLengthSq_neg]

theorem frequencyMagnitude_add_le (k l : WaveVector) :
    frequencyMagnitude (k + l) ≤ frequencyMagnitude k + frequencyMagnitude l := by
  have hsum : waveLengthSq (k + l) = waveLengthSq k + waveLengthSq l + 2 * ∑ i, (k i : ℝ) * (l i : ℝ) := by
    simp only [waveLengthSq, Pi.add_apply, Int.cast_add, Fin.sum_univ_three]
    ring
  have hdot : (∑ i, (k i : ℝ) * (l i : ℝ)) ≤ Real.sqrt (waveLengthSq k) * Real.sqrt (waveLengthSq l) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => (k i : ℝ)) (fun i => (l i : ℝ))
  have hs : waveLengthSq (k + l) ≤ (Real.sqrt (waveLengthSq k) + Real.sqrt (waveLengthSq l)) ^ 2 := by
    rw [hsum]
    nlinarith only [hdot, Real.sq_sqrt (waveLengthSq_nonneg k), Real.sq_sqrt (waveLengthSq_nonneg l)]
  have hroot := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hroot
  simpa only [frequencyMagnitude, mul_add] using mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 2 * Real.pi)

theorem frequencyMagnitude_sub_le (k l : WaveVector) :
    frequencyMagnitude (k - l) ≤ frequencyMagnitude k + frequencyMagnitude l := by
  simpa only [sub_eq_add_neg, frequencyMagnitude_neg] using frequencyMagnitude_add_le k (-l)

private theorem norm_projected_sum_le {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (k : WaveVector) :
    ‖lerayMode k (frequencyUnit • ∑' l, a l)‖ ≤ (4 * (2 * Real.pi)) * ∑' l, ‖a l‖ := by
  calc
    _ ≤ 4 * ‖frequencyUnit • ∑' l, a l‖ := norm_lerayMode_le k _
    _ = (4 * (2 * Real.pi)) * ‖∑' l, a l‖ := by simp only [norm_smul, norm_frequencyUnit, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ha) (by positivity)

private theorem norm_convectionSummand_le_pair (k l : WaveVector) (a b : WaveVector → ComplexVelocity) :
    ‖convectionSummand k a b l‖ ≤ (3 * Real.sqrt (waveLengthSq k)) * (‖a l‖ * ‖b (k - l)‖) := by
  rw [convectionSummand, norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_waveDot_le k (a l)) (norm_nonneg _)

/-- There is no fixed-output contribution when the two input supports are separated by more
    than the output radius. -/
theorem fullProjectedConvection_eq_zero_of_support_gap {a b : WaveVector → ComplexVelocity}
    {R L H : ℝ} {k : WaveVector} (hk : frequencyMagnitude k ≤ R) (hgap : R + L < H)
    (ha : ∀ l, frequencyMagnitude l < H → a l = 0)
    (hb : ∀ l, L < frequencyMagnitude l → b l = 0) : fullProjectedConvection a b k = 0 := by
  have hz (l : WaveVector) : convectionSummand k a b l = 0 := by
    by_cases h : L < frequencyMagnitude (k - l)
    · simp [convectionSummand, hb _ h]
    · have hinput : frequencyMagnitude l ≤ R + L := by
        have hm := frequencyMagnitude_sub_le k (k - l)
        rw [show k - (k - l) = l by abel] at hm
        exact hm.trans (add_le_add hk (le_of_not_gt h))
      simp [convectionSummand, ha _ (hinput.trans_lt hgap)]
  simp only [fullProjectedConvection, hz, tsum_zero, smul_zero, lerayMode_zero]

/-- Bound one output by the convolution of the absolute input coefficients. -/
theorem norm_fullProjectedConvection_le_absolute_sum {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) (k : WaveVector) :
    ‖fullProjectedConvection a b k‖ ≤ (12 * frequencyMagnitude k) * ∑' l, ‖a l‖ * ‖b (k - l)‖ := by
  have hprod : Summable (fun l => ‖a l‖ * ‖b (k - l)‖) :=
    (ha.mul_right (fourierMass b)).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun l => mul_le_mul_of_nonneg_left (norm_le_fourierMass hb (k - l)) (norm_nonneg _))
  have hterm := summable_norm_convectionSummand ha hb k
  have hle : (∑' l, ‖convectionSummand k a b l‖) ≤ (3 * Real.sqrt (waveLengthSq k)) * ∑' l, ‖a l‖ * ‖b (k - l)‖ := by
    rw [← hprod.tsum_mul_left]
    exact hterm.tsum_le_tsum (norm_convectionSummand_le_pair k · a b) (hprod.mul_left _)
  calc
    _ ≤ (4 * (2 * Real.pi)) * ∑' l, ‖convectionSummand k a b l‖ := norm_projected_sum_le hterm k
    _ ≤ (4 * (2 * Real.pi)) * ((3 * Real.sqrt (waveLengthSq k)) * ∑' l, ‖a l‖ * ‖b (k - l)‖) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (12 * frequencyMagnitude k) * ∑' l, ‖a l‖ * ‖b (k - l)‖ := by unfold frequencyMagnitude; ring

/-- A single output is bounded by the product of the input square-sum norms. -/
theorem norm_fullProjectedConvection_le_l2 {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖))
    (ha₂ : Summable (fun k => ‖a k‖ ^ 2)) (hb₂ : Summable (fun k => ‖b k‖ ^ 2)) (k : WaveVector) :
    ‖fullProjectedConvection a b k‖ ≤ (12 * frequencyMagnitude k) *
      (Real.sqrt (∑' l, ‖a l‖ ^ 2) * Real.sqrt (∑' l, ‖b l‖ ^ 2)) := by
  have hprod : Summable (fun l => ‖a l‖ * ‖b (k - l)‖) :=
    (ha.mul_right (fourierMass b)).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun l => mul_le_mul_of_nonneg_left (norm_le_fourierMass hb (k - l)) (norm_nonneg _))
  have hb₂' : Summable (fun l => ‖b (k - l)‖ ^ 2) := (Equiv.subLeft k).summable_iff.mpr hb₂
  have htotal : (∑' l, ‖b (k - l)‖ ^ 2) = ∑' l, ‖b l‖ ^ 2 :=
    (Equiv.subLeft k).tsum_eq (fun l => ‖b l‖ ^ 2)
  have hCS : (∑' l, ‖a l‖ * ‖b (k - l)‖) ≤
      Real.sqrt (∑' l, ‖a l‖ ^ 2) * Real.sqrt (∑' l, ‖b l‖ ^ 2) := by
    apply hprod.tsum_le_of_sum_le
    intro Q
    refine (Real.sum_mul_le_sqrt_mul_sqrt Q (fun l => ‖a l‖) (fun l => ‖b (k - l)‖)).trans ?_
    rw [← htotal]
    exact mul_le_mul (Real.sqrt_le_sqrt (ha₂.sum_le_tsum Q (fun l _ => sq_nonneg _)))
      (Real.sqrt_le_sqrt (hb₂'.sum_le_tsum Q (fun l _ => sq_nonneg _)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (norm_fullProjectedConvection_le_absolute_sum ha hb k).trans
    (mul_le_mul_of_nonneg_left hCS (mul_nonneg (by norm_num) (frequencyMagnitude_nonneg k)))

noncomputable def highInputSummand (R : ℝ) (a : WaveVector → ComplexVelocity) (k l : WaveVector) : ComplexVelocity :=
  if R < frequencyMagnitude l ∨ R < frequencyMagnitude (k - l) then convectionSummand k a a l else 0

noncomputable def highInputConvection (R : ℝ) (a : WaveVector → ComplexVelocity) (k : WaveVector) : ComplexVelocity :=
  lerayMode k (frequencyUnit • ∑' l, highInputSummand R a k l)

noncomputable def lowInputModes (R : ℝ) (a : WaveVector → ComplexVelocity) (k : WaveVector) : ComplexVelocity :=
  if frequencyMagnitude k ≤ R then a k else 0

private theorem summable_norm_highInputSummand {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (R : ℝ) (k : WaveVector) :
    Summable (fun l => ‖highInputSummand R a k l‖) :=
  (summable_norm_convectionSummand ha ha k).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by
    unfold highInputSummand
    split <;> simp only [norm_zero, le_rfl, norm_nonneg]

/-- Keeping both inputs below the cutoff retains precisely the complement of the high-input
    interaction, including all phases and vector components. -/
theorem fullProjectedConvection_eq_low_add_high {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (R : ℝ) (k : WaveVector) :
    fullProjectedConvection a a k =
      fullProjectedConvection (lowInputModes R a) (lowInputModes R a) k + highInputConvection R a k := by
  have hlow : Summable (fun l => ‖lowInputModes R a l‖) :=
    ha.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by unfold lowInputModes; split <;> simp)
  have hterm (l : WaveVector) : convectionSummand k a a l =
      convectionSummand k (lowInputModes R a) (lowInputModes R a) l + highInputSummand R a k l := by
    by_cases h : R < frequencyMagnitude l ∨ R < frequencyMagnitude (k - l)
    · rw [highInputSummand, if_pos h]
      rcases h with h | h
      · simp [convectionSummand, lowInputModes, not_le.mpr h]
      · simp [convectionSummand, lowInputModes, not_le.mpr h]
    · have h₁ : frequencyMagnitude l ≤ R := le_of_not_gt fun hl => h (Or.inl hl)
      have h₂ : frequencyMagnitude (k - l) ≤ R := le_of_not_gt fun hl => h (Or.inr hl)
      simp only [highInputSummand, if_neg h, add_zero, convectionSummand, lowInputModes, if_pos h₁, if_pos h₂]
  have hsum : (∑' l, convectionSummand k a a l) =
      (∑' l, convectionSummand k (lowInputModes R a) (lowInputModes R a) l) + ∑' l, highInputSummand R a k l := by
    simp_rw [hterm]
    exact (summable_norm_convectionSummand hlow hlow k).of_norm.tsum_add
      (summable_norm_highInputSummand ha R k).of_norm
  simp only [fullProjectedConvection, highInputConvection, hsum, smul_add, ← lerayModeCLM_apply, map_add]

noncomputable def modeGradientPower (a : WaveVector → ComplexVelocity) (k : WaveVector) : ℝ :=
  (frequencyMagnitude k * ‖a k‖) ^ 2

private theorem norm_highInputSummand_le {R : ℝ} (hR : 0 < R) {k : WaveVector}
    (hk : 2 * frequencyMagnitude k ≤ R) (a : WaveVector → ComplexVelocity) (l : WaveVector) :
    ‖highInputSummand R a k l‖ ≤
      (3 * Real.sqrt (waveLengthSq k)) * ((2 / R ^ 2) * (modeGradientPower a l + modeGradientPower a (k - l))) := by
  by_cases h : R < frequencyMagnitude l ∨ R < frequencyMagnitude (k - l)
  · have hm₁ : frequencyMagnitude l ≤ frequencyMagnitude k + frequencyMagnitude (k - l) := by
      simpa only [show k - (k - l) = l by abel] using frequencyMagnitude_sub_le k (k - l)
    have hm₂ := frequencyMagnitude_sub_le k l
    have h₁ : R / 2 ≤ frequencyMagnitude l := by rcases h with h | h <;> linarith
    have h₂ : R / 2 ≤ frequencyMagnitude (k - l) := by rcases h with h | h <;> linarith
    let x := frequencyMagnitude l * ‖a l‖
    let y := frequencyMagnitude (k - l) * ‖a (k - l)‖
    have hprod : ((R / 2) * ‖a l‖) * ((R / 2) * ‖a (k - l)‖) ≤ x * y :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)) (by positivity)
        (mul_nonneg (frequencyMagnitude_nonneg _) (norm_nonneg _))
    have hw : ‖a l‖ * ‖a (k - l)‖ ≤ (2 / R ^ 2) * (modeGradientPower a l + modeGradientPower a (k - l)) := by
      change ‖a l‖ * ‖a (k - l)‖ ≤ (2 / R ^ 2) * (x ^ 2 + y ^ 2)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
      nlinarith only [hprod, sq_nonneg (x - y)]
    rw [highInputSummand, if_pos h]
    exact (norm_convectionSummand_le_pair k l a a).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  · rw [highInputSummand, if_neg h, norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The conservative high-input tail has the two-gradient gain before
    applying the output Leray projection. -/
theorem norm_rawHighInputConvection_le {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hgrad : Summable (modeGradientPower a))
    {R : ℝ} (hR : 0 < R) {k : WaveVector} (hk : 2 * frequencyMagnitude k ≤ R) :
    ‖frequencyUnit • (∑' l, highInputSummand R a k l)‖ ≤
      (12 * frequencyMagnitude k / R ^ 2) * ∑' l, modeGradientPower a l := by
  have hterm := summable_norm_highInputSummand ha R k
  let A := ∑' l, modeGradientPower a l
  have hshift : Summable (fun l => modeGradientPower a (k - l)) := (Equiv.subLeft k).summable_iff.mpr hgrad
  have htotal : (∑' l, modeGradientPower a (k - l)) = A := (Equiv.subLeft k).tsum_eq _
  have hsum := (hgrad.add hshift).mul_left ((3 * Real.sqrt (waveLengthSq k)) * (2 / R ^ 2))
  have hle : (∑' l, ‖highInputSummand R a k l‖) ≤ (3 * Real.sqrt (waveLengthSq k)) * ((2 / R ^ 2) * (A + A)) := by
    have h := hterm.tsum_le_tsum (fun l => by
      simpa only [mul_assoc] using norm_highInputSummand_le hR hk a l) hsum
    rw [(hgrad.add hshift).tsum_mul_left, hgrad.tsum_add hshift, htotal, mul_assoc] at h
    exact h
  rw [norm_smul, norm_frequencyUnit]
  calc
    _ ≤ (2 * Real.pi) * ∑' l, ‖highInputSummand R a k l‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm) (by positivity)
    _ ≤ (2 * Real.pi) * ((3 * Real.sqrt (waveLengthSq k)) * ((2 / R ^ 2) * (A + A))) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by unfold frequencyMagnitude; dsimp only [A]; ring

/-- At an output below half the upper cutoff, a pair removed by the upper
    cutoff already clears the original first-input floor. -/
theorem rawHighFirstConvection_eq_low_add_high {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) {M R : ℝ} {k : WaveVector}
    (hM : 2 * M ≤ R) (hk : 2 * frequencyMagnitude k ≤ R) :
    let first (l : WaveVector) := if M < frequencyMagnitude l then a l else 0
    fullConvection first a k =
      fullConvection (lowInputModes R first) (lowInputModes R a) k +
      frequencyUnit • (∑' l, highInputSummand R a k l) := by
  intro first
  have hfirst : Summable (fun l => ‖first l‖) :=
    ha.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by dsimp [first]; split <;> simp)
  have hlow {c : WaveVector → ComplexVelocity} (hc : Summable (fun l => ‖c l‖)) :
      Summable (fun l => ‖lowInputModes R c l‖) :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by unfold lowInputModes; split <;> simp)
  have hterm (l : WaveVector) : convectionSummand k first a l =
      convectionSummand k (lowInputModes R first) (lowInputModes R a) l + highInputSummand R a k l := by
    by_cases h : R < frequencyMagnitude l ∨ R < frequencyMagnitude (k - l)
    · have hl : M < frequencyMagnitude l := by
        have htri := frequencyMagnitude_sub_le k l
        have hpos := frequencyMagnitude_nonneg k
        rcases h with h | h <;> linarith
      rw [highInputSummand, if_pos h]
      rcases h with h | h
      · simp [first, hl, convectionSummand, lowInputModes, not_le.mpr h]
      · simp [first, hl, convectionSummand, lowInputModes, not_le.mpr h]
    · have h₁ : frequencyMagnitude l ≤ R := le_of_not_gt fun hl => h (Or.inl hl)
      have h₂ : frequencyMagnitude (k - l) ≤ R := le_of_not_gt fun hl => h (Or.inr hl)
      simp only [highInputSummand, if_neg h, add_zero, convectionSummand, lowInputModes, if_pos h₁, if_pos h₂]
  have hsum : (∑' l, convectionSummand k first a l) =
      (∑' l, convectionSummand k (lowInputModes R first) (lowInputModes R a) l) +
      ∑' l, highInputSummand R a k l := by
    simp_rw [hterm]
    exact (summable_norm_convectionSummand (hlow hfirst) (hlow ha) k).of_norm.tsum_add
      (summable_norm_highInputSummand ha R k).of_norm
  simp only [fullConvection, hsum, smul_add]

/-- At a low output, the part with either input above `R` has the inverse-square bound from
    the two input derivative weights. -/
theorem norm_highInputConvection_le {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hgrad : Summable (modeGradientPower a))
    {R : ℝ} (hR : 0 < R) {k : WaveVector} (hk : 2 * frequencyMagnitude k ≤ R) :
    ‖highInputConvection R a k‖ ≤
      (48 * frequencyMagnitude k / R ^ 2) * ∑' l, modeGradientPower a l := by
  calc
    _ ≤ 4 * ‖frequencyUnit • (∑' l, highInputSummand R a k l)‖ := norm_lerayMode_le k _
    _ ≤ 4 * ((12 * frequencyMagnitude k / R ^ 2) * ∑' l, modeGradientPower a l) :=
      mul_le_mul_of_nonneg_left (norm_rawHighInputConvection_le ha hgrad hR hk) (by norm_num)
    _ = _ := by ring

/-- Resolve a quadratic interaction by the larger of its two input
    frequencies. Adjacent half-open shells count each pair once. -/
noncomputable def inputShellSummand (lower upper : ℝ) (a : WaveVector → ComplexVelocity)
    (k l : WaveVector) : ComplexVelocity :=
  if max (frequencyMagnitude l) (frequencyMagnitude (k - l)) ∈ Ioc lower upper then
    convectionSummand k a a l else 0

noncomputable def inputShellConvection (lower upper : ℝ) (a : WaveVector → ComplexVelocity)
    (k : WaveVector) : ComplexVelocity :=
  lerayMode k (frequencyUnit • ∑' l, inputShellSummand lower upper a k l)

private theorem summable_norm_inputShellSummand {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (lower upper : ℝ) (k : WaveVector) :
    Summable (fun l => ‖inputShellSummand lower upper a k l‖) :=
  (summable_norm_convectionSummand ha ha k).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by
    unfold inputShellSummand
    split <;> simp only [norm_zero, le_rfl, norm_nonneg]

/-- Inserting a shell leaves the exact high-frequency remainder beyond its
    upper endpoint, including the complex signs of the convolution. -/
theorem highInputConvection_eq_shell_add_high {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) {lower upper : ℝ} (hsize : lower ≤ upper) (k : WaveVector) :
    highInputConvection lower a k = inputShellConvection lower upper a k + highInputConvection upper a k := by
  have hterm (l : WaveVector) : highInputSummand lower a k l =
      inputShellSummand lower upper a k l + highInputSummand upper a k l := by
    simp only [highInputSummand, inputShellSummand, ← lt_max_iff, mem_Ioc]
    by_cases hu : upper < max (frequencyMagnitude l) (frequencyMagnitude (k - l))
    · simp [hu, hsize.trans_lt hu, not_le_of_gt hu]
    · simp [hu, le_of_not_gt hu]
  have hs : (∑' l, highInputSummand lower a k l) =
      (∑' l, inputShellSummand lower upper a k l) + ∑' l, highInputSummand upper a k l := by
    simp_rw [hterm]
    exact (summable_norm_inputShellSummand ha lower upper k).of_norm.tsum_add
      (summable_norm_highInputSummand ha upper k).of_norm
  simp only [highInputConvection, inputShellConvection, hs, smul_add, ← lerayModeCLM_apply, map_add]

/-- The signed sum of consecutive dyadic shells exactly accounts for the
    change in the input cutoff. -/
theorem sum_dyadicInputShellConvection_add_tail {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) {scale : ℝ} (hscale : 0 ≤ scale) (first count : ℕ) (k : WaveVector) :
    (∑ j ∈ Finset.range count,
      inputShellConvection ((2 : ℝ) ^ (first + j) * scale) (2 ^ (first + j + 1) * scale) a k) +
      highInputConvection (2 ^ (first + count) * scale) a k = highInputConvection (2 ^ first * scale) a k := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    change (∑ j ∈ Finset.range n, _) +
      (inputShellConvection ((2 : ℝ) ^ (first + n) * scale) (2 ^ (first + n + 1) * scale) a k +
        highInputConvection (2 ^ (first + n + 1) * scale) a k) = _
    rw [← highInputConvection_eq_shell_add_high ha
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hscale), ih]

set_option maxHeartbeats 1100000 in
/-- The sum over any finite family of high input shells receives the
    inverse-square gain in each shell. The gradient budget is counted
    once, independently of the number of shells. -/
theorem sum_weighted_norm_dyadicInputShellConvection_le {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hgrad : Summable (modeGradientPower a))
    {scale : ℝ} (hscale : 0 < scale) (J : Finset ℕ) (k : WaveVector)
    (hsep : ∀ j ∈ J, 2 * frequencyMagnitude k ≤ (2 : ℝ) ^ j * scale) :
    (∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * ‖inputShellConvection (2 ^ j * scale) (2 ^ (j + 1) * scale) a k‖) ≤
      (48 * frequencyMagnitude k / scale ^ 2) * ∑' l, modeGradientPower a l := by
  let R (j : ℕ) := (2 : ℝ) ^ j * scale
  let M (l : WaveVector) := max (frequencyMagnitude l) (frequencyMagnitude (k - l))
  let t (j : ℕ) (l : WaveVector) := ((2 : ℝ) ^ j) ^ 2 * ‖inputShellSummand (R j) (R (j + 1)) a k l‖
  let C := (3 * Real.sqrt (waveLengthSq k)) * (2 / scale ^ 2)
  let G (l : WaveVector) := modeGradientPower a l + modeGradientPower a (k - l)
  have hR : Monotone R := fun j l hj => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hscale.le
  have hnorm (j : ℕ) := summable_norm_inputShellSummand ha (R j) (R (j + 1)) k
  have ht (j : ℕ) : Summable (t j) := (hnorm j).mul_left _
  have hshift : Summable (fun l => modeGradientPower a (k - l)) := (Equiv.subLeft k).summable_iff.mpr hgrad
  have hG : Summable G := hgrad.add hshift
  have hbound (l : WaveVector) : ∑ j ∈ J, t j l ≤ C * G l := by
    classical
    by_cases hex : ∃ j ∈ J, M l ∈ Ioc (R j) (R (j + 1))
    · obtain ⟨j, hj, hband⟩ := hex
      rw [Finset.sum_eq_single_of_mem j hj]
      · have hhi : R j < frequencyMagnitude l ∨ R j < frequencyMagnitude (k - l) :=
          lt_max_iff.mp hband.1
        have heq : inputShellSummand (R j) (R (j + 1)) a k l = highInputSummand (R j) a k l := by
          rw [inputShellSummand, if_pos hband, highInputSummand, if_pos hhi]
        calc
          t j l ≤ ((2 : ℝ) ^ j) ^ 2 *
              ((3 * Real.sqrt (waveLengthSq k)) * ((2 / (R j) ^ 2) * G l)) := by
            dsimp only [t, G]
            rw [heq]
            exact mul_le_mul_of_nonneg_left
              (norm_highInputSummand_le (mul_pos (pow_pos (by norm_num) _) hscale) (hsep j hj) a l) (sq_nonneg _)
          _ = C * G l := by dsimp only [C, R]; field_simp
      · intro i _ hij
        have hdisj : M l ∉ Ioc (R i) (R (i + 1)) := by
          intro hi
          rcases lt_or_gt_of_ne hij with h | h
          · exact (not_lt_of_ge (hi.2.trans (hR (Nat.succ_le_of_lt h)))) hband.1
          · exact (not_lt_of_ge (hband.2.trans (hR (Nat.succ_le_of_lt h)))) hi.1
        change max (frequencyMagnitude l) (frequencyMagnitude (k - l)) ∉ Ioc (R i) (R (i + 1)) at hdisj
        simp only [t, inputShellSummand, if_neg hdisj, norm_zero, mul_zero]
    · have hz (j : ℕ) (hj : j ∈ J) : t j l = 0 := by
        have hnot : max (frequencyMagnitude l) (frequencyMagnitude (k - l)) ∉ Ioc (R j) (R (j + 1)) :=
          fun h => hex ⟨j, hj, h⟩
        simp only [t, inputShellSummand, if_neg hnot, norm_zero, mul_zero]
      rw [Finset.sum_eq_zero hz]
      dsimp only [C, G, modeGradientPower]
      positivity
  have hsum : Summable (fun l => ∑ j ∈ J, t j l) :=
    (hG.mul_left C).of_nonneg_of_le (fun l => Finset.sum_nonneg fun j _ => by dsimp only [t]; positivity) hbound
  have hGsum : (∑' l, G l) = 2 * ∑' l, modeGradientPower a l := by
    have htotal : (∑' l, modeGradientPower a (k - l)) = ∑' l, modeGradientPower a l :=
      (Equiv.subLeft k).tsum_eq _
    dsimp only [G]
    rw [hgrad.tsum_add hshift, htotal, two_mul]
  calc
    _ ≤ (4 * (2 * Real.pi)) * ∑ j ∈ J, ∑' l, t j l := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [(hnorm j).tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left (norm_projected_sum_le (hnorm j) k) (sq_nonneg _)).trans_eq (by ring)
    _ = (4 * (2 * Real.pi)) * ∑' l, ∑ j ∈ J, t j l := by
      rw [Summable.tsum_finsetSum (fun j hj => ht j)]
    _ ≤ (4 * (2 * Real.pi)) * ∑' l, C * G l := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hsum.tsum_le_tsum hbound (hG.mul_left C)
    _ = _ := by
      rw [hG.tsum_mul_left, hGsum]
      dsimp only [C, frequencyMagnitude]
      ring

theorem modeGradientPower_of_velocity {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hper : PeriodicField w) (a : Space) :
    Summable (modeGradientPower (velocityFourierCoeff w)) ∧
      (∑' k, modeGradientPower (velocityFourierCoeff w) k) ≤ cellIntegral a (gradientSquared w) := by
  let g (k : WaveVector) := ∑ i : Fin 3, ‖gradientAmplitude w (k, i)‖ ^ 2
  have h := gradientAmplitude_hasSum_sq hw hper a
  have hs : Summable g := by
    simpa only [g, tsum_fintype] using h.summable.prod
  have hsum : (∑' k, g k) = cellIntegral a (gradientSquared w) := by
    rw [← h.tsum_eq, h.summable.tsum_prod]
    congr 1
    funext k
    exact (tsum_fintype _).symm
  have hle (k : WaveVector) : modeGradientPower (velocityFourierCoeff w) k ≤ g k := by
    let v : ComplexVelocity := fun i => gradientAmplitude w (k, i)
    have hgn : 0 ≤ g k := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hn : ‖v‖ ≤ Real.sqrt (g k) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
        apply (Real.le_sqrt (norm_nonneg _) hgn).mpr
        exact Finset.single_le_sum (f := fun j : Fin 3 => ‖gradientAmplitude w (k, j)‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hv : v = (frequencyMagnitude k : ℂ) • velocityFourierCoeff w k := rfl
    have hv' : ‖v‖ = frequencyMagnitude k * ‖velocityFourierCoeff w k‖ := by
      rw [hv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frequencyMagnitude_nonneg _)]
    rw [modeGradientPower, ← hv']
    exact (Real.le_sqrt (norm_nonneg _) hgn).mp hn
  have hm := hs.of_nonneg_of_le (fun k => sq_nonneg _) hle
  exact ⟨hm, (hm.tsum_le_tsum hle hs).trans_eq hsum⟩

end NavierStokes
