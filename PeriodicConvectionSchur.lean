import PeriodicConvectionKernel

/-!
# Schur bounds for the periodic convection kernel on dyadic slices

Splitting the phase distance into two packet distances controls the two
variables integrated at a fixed largest shell. For the reverse integral,
one of the other shells is within two dyadic steps, or the kernel vanishes.
-/

open MeasureTheory
open scoped ENNReal

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector

/-- The scale and polarization factor in the convection kernel bound. -/
noncomputable def periodicDyadicConvectionSliceWeight (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) : ℝ :=
  let R₀ := periodicDyadicScale (k 0)
  let R₁ := periodicDyadicScale (k 1)
  let R₂ := periodicDyadicScale (k 2)
  let V := min (R₀ ^ 3 * R₁ ^ 3) (min (R₀ ^ 3 * R₂ ^ 3) (R₁ ^ 3 * R₂ ^ 3))
  R₂ * V * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) / ((R₀ * Real.sqrt R₀) * (R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂))

theorem periodicDyadicConvectionSliceWeight_nonneg (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) :
    0 ≤ periodicDyadicConvectionSliceWeight k e := by
  unfold periodicDyadicConvectionSliceWeight
  dsimp only
  have h₀ := periodicDyadicScale_pos (k 0)
  have h₁ := periodicDyadicScale_pos (k 1)
  have h₂ := periodicDyadicScale_pos (k 2)
  have hV : 0 ≤ min (periodicDyadicScale (k 0) ^ 3 * periodicDyadicScale (k 1) ^ 3)
      (min (periodicDyadicScale (k 0) ^ 3 * periodicDyadicScale (k 2) ^ 3)
        (periodicDyadicScale (k 1) ^ 3 * periodicDyadicScale (k 2) ^ 3)) :=
    le_min (by positivity) (le_min (by positivity) (by positivity))
  positivity

private theorem min_pair_squares_div_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    min (a ^ 2 * b ^ 2) (min (a ^ 2 * c ^ 2) (b ^ 2 * c ^ 2)) / (a * b * c) ≤ min a b := by
  have hterm {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyz : y ≤ z) :
      x ^ 2 * y ^ 2 ≤ x * (x * y * z) := calc
    _ = (x ^ 2 * y) * y := by ring
    _ ≤ (x ^ 2 * y) * z := mul_le_mul_of_nonneg_left hyz (by positivity)
    _ = _ := by ring
  apply (div_le_iff₀ (by positivity : 0 < a * b * c)).mpr
  rw [min_mul_of_nonneg _ _ (by positivity : 0 ≤ a * b * c)]
  apply le_min
  · rcases le_total b c with hbc | hcb
    · exact (min_le_left _ _).trans (hterm ha.le hb.le hbc)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hterm ha.le hc.le hcb)
  · rcases le_total a c with hac | hca
    · exact (min_le_left _ _).trans
        (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hterm hb.le ha.le hac)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hterm hb.le hc.le hca)

/-- The two smaller band volumes compensate the three Gaussian
    normalizations, leaving the smaller input scale to the power (3/2)
    and one output derivative. -/
theorem periodicDyadicConvectionSliceWeight_le (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) :
    let R₀ := periodicDyadicScale (k 0)
    let R₁ := periodicDyadicScale (k 1)
    let R₂ := periodicDyadicScale (k 2)
    periodicDyadicConvectionSliceWeight k e ≤
      R₂ * min (R₀ * Real.sqrt R₀) (R₁ * Real.sqrt R₁) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) := by
  intro R₀ R₁ R₂
  let A₀ := R₀ * Real.sqrt R₀
  let A₁ := R₁ * Real.sqrt R₁
  let A₂ := R₂ * Real.sqrt R₂
  let P := ‖e 0‖ * ‖e 1‖ * ‖e 2‖
  have h₀ : 0 < R₀ := periodicDyadicScale_pos _
  have h₁ : 0 < R₁ := periodicDyadicScale_pos _
  have h₂ : 0 < R₂ := periodicDyadicScale_pos _
  have hsq (r : ℝ) (hr : 0 ≤ r) : (r * Real.sqrt r) ^ 2 = r ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hr]
    ring
  change R₂ * min (R₀ ^ 3 * R₁ ^ 3) (min (R₀ ^ 3 * R₂ ^ 3) (R₁ ^ 3 * R₂ ^ 3)) * P / (A₀ * A₁ * A₂) ≤
    R₂ * min A₀ A₁ * P
  rw [← hsq R₀ h₀.le, ← hsq R₁ h₁.le, ← hsq R₂ h₂.le]
  change R₂ * min (A₀ ^ 2 * A₁ ^ 2) (min (A₀ ^ 2 * A₂ ^ 2) (A₁ ^ 2 * A₂ ^ 2)) * P / (A₀ * A₁ * A₂) ≤ _
  calc
    _ = R₂ * (min (A₀ ^ 2 * A₁ ^ 2) (min (A₀ ^ 2 * A₂ ^ 2) (A₁ ^ 2 * A₂ ^ 2)) / (A₀ * A₁ * A₂)) * P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_pair_squares_div_le (by dsimp only [A₀]; positivity)
        (by dsimp only [A₁]; positivity) (by dsimp only [A₂]; positivity)) h₂.le) (by dsimp only [P]; positivity)

/-- The normalized product of the two smaller band volumes is also
    bounded by the output scale to the power (3/2). -/
theorem periodicDyadicConvectionSliceWeight_le_output (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) :
    let R := periodicDyadicScale (k 2)
    periodicDyadicConvectionSliceWeight k e ≤
      (R ^ 2 * Real.sqrt R) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) := by
  intro R
  let R₀ := periodicDyadicScale (k 0)
  let R₁ := periodicDyadicScale (k 1)
  let A₀ := R₀ * Real.sqrt R₀
  let A₁ := R₁ * Real.sqrt R₁
  let A₂ := R * Real.sqrt R
  let P := ‖e 0‖ * ‖e 1‖ * ‖e 2‖
  have h₀ : 0 < R₀ := periodicDyadicScale_pos _
  have h₁ : 0 < R₁ := periodicDyadicScale_pos _
  have h₂ : 0 < R := periodicDyadicScale_pos _
  have hsq (r : ℝ) (hr : 0 ≤ r) : (r * Real.sqrt r) ^ 2 = r ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hr]
    ring
  change R * min (R₀ ^ 3 * R₁ ^ 3) (min (R₀ ^ 3 * R ^ 3) (R₁ ^ 3 * R ^ 3)) * P / (A₀ * A₁ * A₂) ≤ _
  rw [← hsq R₀ h₀.le, ← hsq R₁ h₁.le, ← hsq R h₂.le]
  change R * min (A₀ ^ 2 * A₁ ^ 2) (min (A₀ ^ 2 * A₂ ^ 2) (A₁ ^ 2 * A₂ ^ 2)) * P / (A₀ * A₁ * A₂) ≤ _
  have h := min_pair_squares_div_le (a := A₂) (b := A₀) (c := A₁)
    (by dsimp only [A₂]; positivity) (by dsimp only [A₀]; positivity) (by dsimp only [A₁]; positivity)
  rw [mul_comm (A₂ ^ 2) (A₀ ^ 2), mul_comm (A₂ ^ 2) (A₁ ^ 2),
    min_comm (A₁ ^ 2 * A₂ ^ 2) (A₀ ^ 2 * A₁ ^ 2),
    ← min_assoc, min_comm (A₀ ^ 2 * A₂ ^ 2) (A₀ ^ 2 * A₁ ^ 2), min_assoc,
    show A₂ * A₀ * A₁ = A₀ * A₁ * A₂ by ring] at h
  calc
    _ = R * (min (A₀ ^ 2 * A₁ ^ 2) (min (A₀ ^ 2 * A₂ ^ 2) (A₁ ^ 2 * A₂ ^ 2)) /
        (A₀ * A₁ * A₂)) * P := by ring
    _ ≤ R * A₂ * P := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.trans (min_le_left _ _)) h₂.le) (by dsimp only [P]; positivity)
    _ = _ := by dsimp only [A₂, P]; ring

/-- Convection kernel norm with a polynomial phase weight. Bounding this
    integral also bounds the unweighted integral on the phase tail. -/
noncomputable def periodicDyadicConvectionWeightedNorm (m : ℕ) (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (z : Fin 3 → PacketPoint) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)) ^ m) *
    ‖periodicDyadicConvectionKernel (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) (e 0) (e 1) (e 2)‖ₑ

theorem periodicDyadicConvectionPhaseDistance_nonneg (k : Fin 3 → ℤ) (z : Fin 3 → PacketPoint) :
    0 ≤ periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) := by
  let R (i : Fin 3) := periodicDyadicScale (k i)
  have hR (i : Fin 3) : 0 < R i := periodicDyadicScale_pos _
  have hx (i j : Fin 3) : 0 ≤ min (R i) (R j) * ‖(z j).1 - (z i).1‖ :=
    mul_nonneg (le_min (hR i).le (hR j).le) (norm_nonneg _)
  have hf (i : Fin 3) : 0 ≤ frequencyMagnitude (z i).2 / R i :=
    div_nonneg (frequencyMagnitude_nonneg _) (hR i).le
  have hdefect : 0 ≤ frequencyMagnitude ((z 2).2 - (z 0).2 - (z 1).2) / max (R 0) (max (R 1) (R 2)) :=
    div_nonneg (frequencyMagnitude_nonneg _) ((hR 0).le.trans (le_max_left _ _))
  exact add_nonneg (add_nonneg (add_nonneg (hx 0 1) (hx 1 2)) (hx 0 2))
    (add_nonneg (add_nonneg (add_nonneg hdefect (hf 0)) (hf 1)) (hf 2))

/-- The three-packet phase distance dominates the spatial distance of any
    distinct pair and the frequency of its second leg. -/
theorem periodicPacketMixedDistance_le_convectionPhaseDistance (k : Fin 3 → ℤ)
    (z : Fin 3 → PacketPoint) {i j : Fin 3} (hij : i ≠ j) :
    periodicPacketMixedDistance (min (periodicDyadicScale (k i)) (periodicDyadicScale (k j)))
      (periodicDyadicScale (k j)) ((z i).1, 0) (z j) ≤
      periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) := by
  let R (p : Fin 3) := periodicDyadicScale (k p)
  let x (p q : Fin 3) := min (R p) (R q) * ‖(z q).1 - (z p).1‖
  let f (p : Fin 3) := frequencyMagnitude (z p).2 / R p
  let d := frequencyMagnitude ((z 2).2 - (z 0).2 - (z 1).2) / max (R 0) (max (R 1) (R 2))
  have hR (i : Fin 3) : 0 < R i := periodicDyadicScale_pos _
  have hx (p q : Fin 3) : 0 ≤ x p q := mul_nonneg (le_min (hR p).le (hR q).le) (norm_nonneg _)
  have x_comm (p q : Fin 3) : x p q = x q p := by
    dsimp only [x]
    rw [min_comm, norm_sub_rev]
  have hf (p : Fin 3) : 0 ≤ f p := div_nonneg (frequencyMagnitude_nonneg _) (hR p).le
  have hd : 0 ≤ d := div_nonneg (frequencyMagnitude_nonneg _) ((hR 0).le.trans (le_max_left _ _))
  have hspatial : x i j ≤ x 0 1 + x 1 2 + x 0 2 := by
    have h₀₁ : x 0 1 ≤ x 0 1 + x 1 2 + x 0 2 := by linarith only [hx 1 2, hx 0 2]
    have h₁₂ : x 1 2 ≤ x 0 1 + x 1 2 + x 0 2 := by linarith only [hx 0 1, hx 0 2]
    have h₀₂ : x 0 2 ≤ x 0 1 + x 1 2 + x 0 2 := by linarith only [hx 0 1, hx 1 2]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact h₀₁
      | exact h₁₂
      | exact h₀₂
      | exact (x_comm 1 0).le.trans h₀₁
      | exact (x_comm 2 1).le.trans h₁₂
      | exact (x_comm 2 0).le.trans h₀₂
  have hfreq : f j ≤ d + f 0 + f 1 + f 2 := by
    have h₀ : f 0 ≤ d + f 0 + f 1 + f 2 := by linarith only [hd, hf 1, hf 2]
    have h₁ : f 1 ≤ d + f 0 + f 1 + f 2 := by linarith only [hd, hf 0, hf 2]
    have h₂ : f 2 ≤ d + f 0 + f 1 + f 2 := by linarith only [hd, hf 0, hf 1]
    fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂
  change min (R i) (R j) * ‖(z i).1 - (z j).1‖ + frequencyMagnitude (0 - (z j).2) / R j ≤
    x 0 1 + x 1 2 + x 0 2 + (d + f 0 + f 1 + f 2)
  rw [norm_sub_rev, zero_sub, frequencyMagnitude_neg]
  exact add_le_add hspatial hfreq

/-- Any two distinct legs of a near triple have spatial displacement
    bounded by the sum of their reciprocal shell scales. -/
theorem norm_sub_packetCenter_le_of_convectionPhaseDistance
    (k : Fin 3 → ℤ) (z : Fin 3 → PacketPoint) {i j : Fin 3} (hij : i ≠ j)
    {L : ℝ}
    (hnear : periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) ≤ L) :
    ‖(z i).1 - (z j).1‖ ≤
      L * ((periodicDyadicScale (k i))⁻¹ + (periodicDyadicScale (k j))⁻¹) := by
  let R := periodicDyadicScale (k i)
  let S := periodicDyadicScale (k j)
  have hR : 0 < R := periodicDyadicScale_pos _
  have hS : 0 < S := periodicDyadicScale_pos _
  have hL : 0 ≤ L := (periodicDyadicConvectionPhaseDistance_nonneg k z).trans hnear
  have hphase := (periodicPacketMixedDistance_le_convectionPhaseDistance k z hij).trans hnear
  change min R S * ‖(z i).1 - (z j).1‖ + frequencyMagnitude (0 - (z j).2) / S ≤ L at hphase
  have hspace : min R S * ‖(z i).1 - (z j).1‖ ≤ L :=
    (le_add_of_nonneg_right (div_nonneg (frequencyMagnitude_nonneg _) hS.le)).trans hphase
  have hrecip : (min R S)⁻¹ ≤ R⁻¹ + S⁻¹ := by
    rcases le_total R S with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (inv_nonneg.mpr hS.le)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (inv_nonneg.mpr hR.le)
  calc
    _ ≤ L / min R S := (le_div_iff₀ (lt_min hR hS)).mpr (by simpa only [mul_comm] using hspace)
    _ ≤ L * (R⁻¹ + S⁻¹) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hrecip hL

/-- The weighted convection kernel has a radial majorant for the
    continuous frame and for its sampled ownership grid. -/
theorem periodicDyadicConvectionWeightedNorm_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      (z : Fin 3 → PacketPoint),
      periodicDyadicConvectionWeightedNorm m k e z ≤
        ENNReal.ofReal ((C * periodicDyadicConvectionSliceWeight k e) /
          (1 + periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)) ^ 16) := by
  obtain ⟨C, hC, h⟩ := norm_periodicDyadicConvectionKernel_le_full_phase (m + 16)
  refine ⟨C, hC, fun k hk e z => ?_⟩
  let D := periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)
  let W := periodicDyadicConvectionSliceWeight k e
  have hD : 0 ≤ D := periodicDyadicConvectionPhaseDistance_nonneg k z
  have hDp : 0 < 1 + D := by positivity
  have hK := h (hk 0) (hk 1) (hk 2) (z 0) (z 1) (z 2) (e 0) (e 1) (e 2)
  have hKW : ‖periodicDyadicConvectionKernel (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) (e 0) (e 1) (e 2)‖ ≤
      C * W / (1 + D) ^ (m + 16) := hK.trans_eq (by
        let X := (1 + D) ^ (m + 16)
        change _ / (_ * X) = C * W / X
        rw [← div_div]
        congr 1
        dsimp only [W, periodicDyadicConvectionSliceWeight]
        ring)
  have hKe :
      ‖periodicDyadicConvectionKernel (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) (e 0) (e 1) (e 2)‖ₑ ≤
        ENNReal.ofReal (C * W / (1 + D) ^ (m + 16)) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hKW
  calc
    _ ≤ ENNReal.ofReal ((1 + D) ^ m) * ENNReal.ofReal (C * W / (1 + D) ^ (m + 16)) :=
      mul_le_mul' le_rfl hKe
    _ = _ := by
      change _ = ENNReal.ofReal (C * W / (1 + D) ^ 16)
      rw [← ENNReal.ofReal_mul (pow_nonneg hDp.le _)]
      congr 1
      rw [pow_add]
      field_simp [hDp.ne']

private noncomputable def packetInversePow (R S : ℝ) (x : PacketTorus) (z : PacketPoint) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (1 + periodicPacketMixedDistance R S (x, 0) z) ^ 8)

private theorem measurable_packetInversePow (R S : ℝ) (x : PacketTorus) :
    Measurable (packetInversePow R S x) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.div ((measurable_const.add (measurable_periodicPacketMixedDistance_right _ _ _)).pow_const _))

/-- Split inverse-power decay against two distances bounded by the same
    phase distance. -/
theorem radial_inverse_pow_le_mul {D a b K : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (haD : a ≤ D) (hbD : b ≤ D) :
    ENNReal.ofReal (K / (1 + D) ^ 16) ≤
      ENNReal.ofReal K * ENNReal.ofReal (1 / (1 + a) ^ 8) * ENNReal.ofReal (1 / (1 + b) ^ 8) := by
  have hD : 0 ≤ D := ha.trans haD
  rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (by positivity), mul_one_div, mul_one_div, div_div]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_left hK (by positivity)
  calc
    _ ≤ (1 + D) ^ 8 * (1 + D) ^ 8 := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl haD) _)
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hbD) _)
      (by positivity) (by positivity)
    _ = _ := by rw [← pow_add]

/-- With a gap of three dyadic shells, the largest leg cannot satisfy the
    convection frequency relation with the other two. -/
theorem periodicDyadicConvectionWeightedNorm_eq_zero_of_index_gap (m : ℕ)
    (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) (z : Fin 3 → PacketPoint) {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hgap : max (k j) (k l) + 3 ≤ k i) :
    periodicDyadicConvectionWeightedNorm m k e z = 0 := by
  have hgap' : max (k 1) (k 2) + 3 ≤ k 0 ∨ max (k 0) (k 2) + 3 ≤ k 1 ∨
      max (k 0) (k 1) + 3 ≤ k 2 := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first
      | exact (hij rfl).elim
      | exact (hil rfl).elim
      | exact (hjl rfl).elim
      | exact Or.inl hgap
      | left; rwa [max_comm]
      | exact Or.inr (Or.inl hgap)
      | right; left; rwa [max_comm]
      | exact Or.inr (Or.inr hgap)
      | right; right; rwa [max_comm]
  rw [periodicDyadicConvectionWeightedNorm,
    periodicDyadicConvectionKernel_eq_zero_of_scale_gap hgap', enorm_zero, mul_zero]

/-- The two absolute Schur integrals on a fixed triple of dyadic slices.
    Any largest shell may be the single variable. The polynomial phase
    weight provides the same bounds for tails of any order. -/
theorem lintegral_periodicDyadicConvectionWeightedNorm_schur (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      (∀ z : Fin 3 → PacketPoint,
        (∫⁻ u, ∫⁻ v, periodicDyadicConvectionWeightedNorm m k e
          (Function.update (Function.update z j u) l v) ∂periodicPacketMeasure ∂periodicPacketMeasure) ≤
          ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e)) ∧
      (∀ z : Fin 3 → PacketPoint,
        (∫⁻ u, periodicDyadicConvectionWeightedNorm m k e (Function.update z i u) ∂periodicPacketMeasure) ≤
          ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e)) := by
  obtain ⟨C, hC, hmajor⟩ := periodicDyadicConvectionWeightedNorm_le m
  obtain ⟨A, hA, hradial⟩ := lintegral_periodicPacketMixedDistance_inverse_pow 0
  let B := C * (A ^ 2 + 64 * A)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro k hk e i j l hij hil hjl hj hl
  let R (p : Fin 3) := periodicDyadicScale (k p)
  let D (z : Fin 3 → PacketPoint) :=
    periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)
  let W := periodicDyadicConvectionSliceWeight k e
  have hW : 0 ≤ W := periodicDyadicConvectionSliceWeight_nonneg k e
  have hCW : 0 ≤ C * W := mul_nonneg hC hW
  have hR (p : Fin 3) : 0 < R p := periodicDyadicScale_pos _
  have hR₁ (p : Fin 3) : 1 ≤ R p := by
    simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono (hk p)
  have hRj : R j ≤ R i := periodicDyadicScale_mono hj
  have hRl : R l ≤ R i := periodicDyadicScale_mono hl
  have hminj : min (periodicDyadicScale (k i)) (periodicDyadicScale (k j)) = periodicDyadicScale (k j) :=
    min_eq_right hRj
  have hminl : min (periodicDyadicScale (k i)) (periodicDyadicScale (k l)) = periodicDyadicScale (k l) :=
    min_eq_right hRl
  have int_radial (Rₛ Rf : ℝ) (hRₛ : 0 < Rₛ) (hRf : 1 ≤ Rf) (x : PacketTorus) :
      (∫⁻ z, packetInversePow Rₛ Rf x z ∂periodicPacketMeasure) ≤
        ENNReal.ofReal (A * (Rf / Rₛ) ^ 3) := (hradial hRₛ hRf (x, 0)).1
  constructor
  · intro z
    let Z (u v : PacketPoint) := Function.update (Function.update z j u) l v
    let F := packetInversePow (R j) (R j) (z i).1
    let G := packetInversePow (R l) (R l) (z i).1
    have hF : Measurable F := measurable_packetInversePow _ _ _
    have hG : Measurable G := measurable_packetInversePow _ _ _
    have hFint : (∫⁻ u, F u ∂periodicPacketMeasure) ≤ ENNReal.ofReal A := by
      simpa only [div_self (hR j).ne', one_pow, mul_one] using int_radial (R j) (R j) (hR j) (hR₁ j) (z i).1
    have hGint : (∫⁻ v, G v ∂periodicPacketMeasure) ≤ ENNReal.ofReal A := by
      simpa only [div_self (hR l).ne', one_pow, mul_one] using int_radial (R l) (R l) (hR l) (hR₁ l) (z i).1
    have hdom (u v : PacketPoint) : periodicDyadicConvectionWeightedNorm m k e (Z u v) ≤
        ENNReal.ofReal (C * W) * F u * G v := by
      let a := periodicPacketMixedDistance (R j) (R j) ((z i).1, 0) u
      let b := periodicPacketMixedDistance (R l) (R l) ((z i).1, 0) v
      have haD : a ≤ D (Z u v) := by
        simpa only [Z, Function.update_of_ne hij, Function.update_of_ne hil, Function.update_of_ne hjl,
          Function.update_self, hminj] using
          periodicPacketMixedDistance_le_convectionPhaseDistance k (Z u v) hij
      have hbD : b ≤ D (Z u v) := by
        simpa only [Z, Function.update_of_ne hij, Function.update_of_ne hil,
          Function.update_self, hminl] using
          periodicPacketMixedDistance_le_convectionPhaseDistance k (Z u v) hil
      exact (hmajor k hk e (Z u v)).trans (radial_inverse_pow_le_mul hCW
        (periodicPacketMixedDistance_nonneg (hR j).le (hR j).le _ _)
        (periodicPacketMixedDistance_nonneg (hR l).le (hR l).le _ _) haD hbD)
    calc
      _ ≤ ∫⁻ u, ∫⁻ v, ENNReal.ofReal (C * W) * F u * G v ∂periodicPacketMeasure ∂periodicPacketMeasure :=
        lintegral_mono fun u => lintegral_mono (hdom u)
      _ = ∫⁻ u, (ENNReal.ofReal (C * W) * F u) * (∫⁻ v, G v ∂periodicPacketMeasure) ∂periodicPacketMeasure := by
        apply lintegral_congr
        intro u
        exact lintegral_const_mul _ hG
      _ = (ENNReal.ofReal (C * W) * ∫⁻ u, F u ∂periodicPacketMeasure) *
          (∫⁻ v, G v ∂periodicPacketMeasure) := by
        rw [lintegral_mul_const _ (measurable_const.mul hF), lintegral_const_mul _ hF]
      _ ≤ (ENNReal.ofReal (C * W) * ENNReal.ofReal A) * ENNReal.ofReal A :=
        mul_le_mul' (mul_le_mul' le_rfl hFint) hGint
      _ = ENNReal.ofReal ((C * A ^ 2) * W) := by
        rw [← ENNReal.ofReal_mul hCW, ← ENNReal.ofReal_mul (mul_nonneg hCW hA)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC) hW)
  · intro z
    by_cases hgap : max (k j) (k l) + 3 ≤ k i
    · simp only [periodicDyadicConvectionWeightedNorm_eq_zero_of_index_gap m k e _ hij hil hjl hgap,
        lintegral_zero, zero_le]
    obtain ⟨p, hpi, hpi₁, hpi₂⟩ : ∃ p, p ≠ i ∧ k p ≤ k i ∧ k i ≤ k p + 2 := by
      rcases le_total (k j) (k l) with h | h
      · rw [max_eq_right h] at hgap
        exact ⟨l, hil.symm, hl, by omega⟩
      · rw [max_eq_left h] at hgap
        exact ⟨j, hij.symm, hj, by omega⟩
    have hRp : R p ≤ R i := periodicDyadicScale_mono hpi₁
    have hminp : min (periodicDyadicScale (k p)) (periodicDyadicScale (k i)) = periodicDyadicScale (k p) :=
      min_eq_left hRp
    have hratio : R i / R p ≤ 4 := by
      apply (div_le_iff₀ (hR p)).mpr
      calc
        _ ≤ periodicDyadicScale (k p + 2) := periodicDyadicScale_mono hpi₂
        _ = _ := by dsimp only [R, periodicDyadicScale]; rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num [mul_comm]
    let F := packetInversePow (R p) (R i) (z p).1
    have hF := measurable_packetInversePow (R p) (R i) (z p).1
    have hFint : (∫⁻ u, F u ∂periodicPacketMeasure) ≤ ENNReal.ofReal (64 * A) := by
      refine (int_radial (R p) (R i) (hR p) (hR₁ i) (z p).1).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ A * (4 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (hR i).le (hR p).le) hratio _) hA
        _ = _ := by ring
    have hdom (u : PacketPoint) : periodicDyadicConvectionWeightedNorm m k e (Function.update z i u) ≤
        ENNReal.ofReal (C * W) * F u := by
      let a := periodicPacketMixedDistance (R p) (R i) ((z p).1, 0) u
      have ha : 0 ≤ a := periodicPacketMixedDistance_nonneg (hR p).le (hR i).le _ _
      have haD : a ≤ D (Function.update z i u) := by
        simpa only [Function.update_of_ne hpi, Function.update_self, hminp] using
          periodicPacketMixedDistance_le_convectionPhaseDistance k (Function.update z i u) hpi
      have hD : 0 ≤ D (Function.update z i u) := ha.trans haD
      rw [show F u = ENNReal.ofReal (1 / (1 + a) ^ 8) from rfl, ← ENNReal.ofReal_mul hCW, mul_one_div]
      refine (hmajor k hk e (Function.update z i u)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_left hCW (by positivity) (calc
        _ ≤ (1 + D (Function.update z i u)) ^ 8 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [haD]) _
        _ ≤ _ := pow_le_pow_right₀ (by linarith only [hD]) (by decide))
    calc
      _ ≤ ∫⁻ u, ENNReal.ofReal (C * W) * F u ∂periodicPacketMeasure := lintegral_mono hdom
      _ = ENNReal.ofReal (C * W) * ∫⁻ u, F u ∂periodicPacketMeasure := lintegral_const_mul _ hF
      _ ≤ ENNReal.ofReal (C * W) * ENNReal.ofReal (64 * A) := mul_le_mul' le_rfl hFint
      _ = ENNReal.ofReal ((C * (64 * A)) * W) := by rw [← ENNReal.ofReal_mul hCW]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg A)) hC) hW)

/-- Absolute kernel restricted to triples whose normalized phase distance
    is at least the threshold. -/
noncomputable def periodicDyadicConvectionTailNorm (L : ℝ) (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (z : Fin 3 → PacketPoint) : ℝ≥0∞ :=
  Set.indicator {z | L ≤ periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)}
    (fun z => ‖periodicDyadicConvectionKernel (k 0) (k 1) (k 2)
      (z 0) (z 1) (z 2) (e 0) (e 1) (e 2)‖ₑ) z

private theorem measurable_periodicDyadicSolenoidalPacket_component (k : ℤ) (e : ComplexVelocity)
    (n : WaveVector) (i : Fin 3) :
    Measurable (fun z : PacketPoint =>
      periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
        (periodicDyadicBandModes k) (periodicDyadicBand k) z e n i) := by
  simp only [periodicSolenoidalPacketModes_eq]
  by_cases hn : n ∈ periodicDyadicBandModes k
  · simp only [if_pos hn, Pi.smul_apply, smul_eq_mul]
    have hφ : Measurable (fun z : PacketPoint => UnitAddTorus.mFourier (-n) z.1) :=
      (UnitAddTorus.mFourier (-n)).continuous.measurable.comp measurable_fst
    have hc : Measurable (fun q : WaveVector =>
        UnitAddTorus.mFourierCoeff (periodicGaussianWindow (periodicDyadicScale k)) (n - q)) :=
      measurable_of_countable _
    exact ((measurable_const.mul hφ).mul (hc.comp measurable_snd)).mul measurable_const
  · simp only [if_neg hn, Pi.zero_apply]
    exact measurable_const

private theorem measurable_periodicDyadicConvectionKernel_indexed (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) :
    Measurable (fun z : Fin 3 → PacketPoint =>
      periodicDyadicConvectionKernel (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) (e 0) (e 1) (e 2)) := by
  let A (p : Fin 3) (n : WaveVector) (z : Fin 3 → PacketPoint) :=
    periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale (k p)))
      (periodicDyadicBandModes (k p)) (periodicDyadicBand (k p)) (z p) (e p) n
  let F (n m : WaveVector) (z : Fin 3 → PacketPoint) := (frequencyUnit * waveDot n (A 0 m z)) *
    (∑ i : Fin 3, (starRingEnd ℂ) (A 2 n z i) * A 1 (n - m) z i)
  have hK (z : Fin 3 → PacketPoint) :
      periodicDyadicConvectionKernel (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) (e 0) (e 1) (e 2) =
        ∑ n ∈ periodicDyadicBandModes (k 2),
          ∑ m ∈ (periodicDyadicBandModes (k 0)).filter (fun m => n - m ∈ periodicDyadicBandModes (k 1)), F n m z :=
    inner_periodicSolenoidalPacket_convection_eq_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hA (p : Fin 3) (n : WaveVector) (i : Fin 3) : Measurable (fun z => A p n z i) :=
    (measurable_periodicDyadicSolenoidalPacket_component (k p) (e p) n i).comp (measurable_pi_apply p)
  rw [show _ = _ from funext hK]
  apply Finset.measurable_fun_sum
  intro n _
  apply Finset.measurable_fun_sum
  intro m _
  apply Measurable.mul
  · apply measurable_const.mul
    exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hA 0 m i)
  · exact Finset.measurable_fun_sum _ fun i _ =>
      (Complex.continuous_conj.measurable.comp (hA 2 n i)).mul (hA 1 (n - m) i)

theorem measurable_periodicDyadicConvectionPhaseDistance_indexed (k : Fin 3 → ℤ) :
    Measurable (fun z : Fin 3 → PacketPoint =>
      periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)) := by
  let R (i : Fin 3) := periodicDyadicScale (k i)
  have hx (i j : Fin 3) : Measurable (fun z : Fin 3 → PacketPoint =>
      min (R i) (R j) * ‖(z j).1 - (z i).1‖) :=
    measurable_const.mul (((measurable_pi_apply j).fst.sub (measurable_pi_apply i).fst).norm)
  have hf (i : Fin 3) : Measurable (fun z : Fin 3 → PacketPoint => frequencyMagnitude (z i).2 / R i) :=
    ((measurable_of_countable frequencyMagnitude).comp (measurable_pi_apply i).snd).div_const _
  have hd : Measurable (fun z : Fin 3 → PacketPoint =>
      frequencyMagnitude ((z 2).2 - (z 0).2 - (z 1).2) / max (R 0) (max (R 1) (R 2))) :=
    ((measurable_of_countable frequencyMagnitude).comp
      (((measurable_pi_apply 2).snd.sub (measurable_pi_apply 0).snd).sub (measurable_pi_apply 1).snd)).div_const _
  exact (((hx 0 1).add (hx 1 2)).add (hx 0 2)).add (((hd.add (hf 0)).add (hf 1)).add (hf 2))

theorem measurable_periodicDyadicConvectionTailNorm (L : ℝ) (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) :
    Measurable (periodicDyadicConvectionTailNorm L k e) :=
  (continuous_enorm.measurable.comp (measurable_periodicDyadicConvectionKernel_indexed k e)).indicator
    (measurableSet_le measurable_const (measurable_periodicDyadicConvectionPhaseDistance_indexed k))

private theorem periodicDyadicConvectionTailNorm_le (m : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) (z : Fin 3 → PacketPoint) :
    periodicDyadicConvectionTailNorm L k e z ≤ ENNReal.ofReal (1 / (1 + L) ^ m) *
      periodicDyadicConvectionWeightedNorm m k e z := by
  let D := periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)
  let K := ‖periodicDyadicConvectionKernel (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) (e 0) (e 1) (e 2)‖ₑ
  change (if L ≤ D then K else 0) ≤ ENNReal.ofReal (1 / (1 + L) ^ m) * (ENNReal.ofReal ((1 + D) ^ m) * K)
  split_ifs with h
  · have hL' : 0 < 1 + L := by positivity
    have hmul : 1 ≤ (1 / (1 + L) ^ m) * (1 + D) ^ m := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (pow_pos hL' _), one_mul]
      exact pow_le_pow_left₀ hL'.le (by linarith only [h]) _
    calc
      _ = ENNReal.ofReal 1 * K := by rw [ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((1 / (1 + L) ^ m) * (1 + D) ^ m) * K :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hmul) le_rfl
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  · exact zero_le _

/-- Both Schur integrals of the discarded triples decay at any polynomial
    order in the phase threshold. -/
theorem lintegral_periodicDyadicConvectionTailNorm_schur (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i → ∀ {L : ℝ}, 0 ≤ L →
      (∀ z : Fin 3 → PacketPoint,
        (∫⁻ u, ∫⁻ v, periodicDyadicConvectionTailNorm L k e
          (Function.update (Function.update z j u) l v) ∂periodicPacketMeasure ∂periodicPacketMeasure) ≤
          ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e / (1 + L) ^ m)) ∧
      (∀ z : Fin 3 → PacketPoint,
        (∫⁻ u, periodicDyadicConvectionTailNorm L k e (Function.update z i u) ∂periodicPacketMeasure) ≤
          ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e / (1 + L) ^ m)) := by
  obtain ⟨B, hB, h⟩ := lintegral_periodicDyadicConvectionWeightedNorm_schur m
  refine ⟨B, hB, ?_⟩
  intro k hk e i j l hij hil hjl hj hl L hL
  obtain ⟨hrow, hcol⟩ := h k hk e hij hil hjl hj hl
  let T := ENNReal.ofReal (1 / (1 + L) ^ m)
  let W := periodicDyadicConvectionSliceWeight k e
  have hT : T ≠ ⊤ := ENNReal.ofReal_ne_top
  have hTW : T * ENNReal.ofReal (B * W) = ENNReal.ofReal (B * W / (1 + L) ^ m) := by
    dsimp only [T]
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div, one_mul]
  constructor
  · intro z
    let Z (u v : PacketPoint) := Function.update (Function.update z j u) l v
    calc
      _ ≤ ∫⁻ u, ∫⁻ v, T * periodicDyadicConvectionWeightedNorm m k e (Z u v)
          ∂periodicPacketMeasure ∂periodicPacketMeasure :=
        lintegral_mono fun u => lintegral_mono fun v => periodicDyadicConvectionTailNorm_le m hL k e (Z u v)
      _ = T * (∫⁻ u, ∫⁻ v, periodicDyadicConvectionWeightedNorm m k e (Z u v)
          ∂periodicPacketMeasure ∂periodicPacketMeasure) := by simp_rw [lintegral_const_mul' _ _ hT]
      _ ≤ _ := (mul_le_mul' le_rfl (hrow z)).trans_eq hTW
  · intro z
    calc
      _ ≤ ∫⁻ u, T * periodicDyadicConvectionWeightedNorm m k e (Function.update z i u) ∂periodicPacketMeasure :=
        lintegral_mono fun u => periodicDyadicConvectionTailNorm_le m hL k e (Function.update z i u)
      _ = T * ∫⁻ u, periodicDyadicConvectionWeightedNorm m k e (Function.update z i u) ∂periodicPacketMeasure :=
        lintegral_const_mul' _ _ hT
      _ ≤ _ := (mul_le_mul' le_rfl (hcol z)).trans_eq hTW

private theorem lintegral_pairing_sq_le_of_schur {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {K : X × Y → ℝ≥0∞}
    (hK : Measurable K) {f : Y → ℝ≥0∞} (hf : Measurable f) {g : X → ℝ≥0∞} (hg : Measurable g)
    {A B : ℝ≥0∞} (hrow : ∀ᵐ x ∂μ, (∫⁻ y, K (x, y) ∂ν) ≤ A)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, K (x, y) ∂μ) ≤ B) :
    (∫⁻ x, g x * (∫⁻ y, K (x, y) * f y ∂ν) ∂μ) ^ 2 ≤
      (A * B) * (∫⁻ x, g x ^ 2 ∂μ) * (∫⁻ y, f y ^ 2 ∂ν) := by
  let H (x : X) := ∫⁻ y, K (x, y) * f y ∂ν
  have hH : Measurable H := (hK.mul (hf.comp measurable_snd)).lintegral_prod_right
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hg.aemeasurable hH.aemeasurable
  have hhalf (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hpow (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hsq : (∫⁻ x, g x * H x ∂μ) ^ (2 : ℕ) ≤ (∫⁻ x, g x ^ (2 : ℕ) ∂μ) * (∫⁻ x, H x ^ (2 : ℕ) ∂μ) := by
    simpa only [mul_pow, hhalf, hpow] using pow_le_pow_left' hhold 2
  calc
    _ ≤ _ := hsq
    _ ≤ (∫⁻ x, g x ^ 2 ∂μ) * ((A * B) * ∫⁻ y, f y ^ 2 ∂ν) :=
      mul_le_mul' le_rfl (lintegral_kernel_schur hK hf hrow hcol)
    _ = _ := by ac_rfl

private theorem lintegral_periodicPacketTensorPairing_sq_le_of_schur
    {R : (Fin 3 → PacketPoint) → ℝ≥0∞} (hR : Measurable R) {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {M : ℝ≥0∞}
    (hrow : ∀ z : Fin 3 → PacketPoint,
      (∫⁻ u, ∫⁻ v, R (Function.update (Function.update z j u) l v)
        ∂periodicPacketMeasure ∂periodicPacketMeasure) ≤ M)
    (hcol : ∀ z : Fin 3 → PacketPoint,
      (∫⁻ x, R (Function.update z i x) ∂periodicPacketMeasure) ≤ M)
    (z : Fin 3 → PacketPoint) {g : PacketPoint → ℝ≥0∞} (hg : Measurable g)
    {F : PacketPoint × PacketPoint → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, g x * (∫⁻ u, ∫⁻ v, R (Function.update (Function.update (Function.update z i x) j u) l v) *
      F (u, v) ∂periodicPacketMeasure ∂periodicPacketMeasure) ∂periodicPacketMeasure) ^ 2 ≤
      M ^ 2 * (∫⁻ x, g x ^ 2 ∂periodicPacketMeasure) *
        (∫⁻ y, F y ^ 2 ∂(periodicPacketMeasure.prod periodicPacketMeasure)) := by
  let μ := periodicPacketMeasure
  let ν := μ.prod μ
  let Z (p : PacketPoint × (PacketPoint × PacketPoint)) :=
    Function.update (Function.update (Function.update z i p.1) j p.2.1) l p.2.2
  let K := R ∘ Z
  have hZ : Measurable Z := by
    apply measurable_pi_lambda
    intro p
    by_cases hpi : p = i
    · subst p
      simpa only [Z, Function.update_of_ne hil, Function.update_of_ne hij, Function.update_self] using
        (measurable_fst : Measurable (fun p : PacketPoint × (PacketPoint × PacketPoint) => p.1))
    by_cases hpj : p = j
    · subst p
      simpa only [Z, Function.update_of_ne hjl, Function.update_self] using
        (measurable_fst.comp measurable_snd : Measurable (fun p : PacketPoint × (PacketPoint × PacketPoint) => p.2.1))
    by_cases hpl : p = l
    · subst p
      simpa only [Z, Function.update_self] using
        (measurable_snd.comp measurable_snd : Measurable (fun p : PacketPoint × (PacketPoint × PacketPoint) => p.2.2))
    · simpa only [Z, Function.update_of_ne hpi, Function.update_of_ne hpj, Function.update_of_ne hpl] using
        (measurable_const : Measurable (fun _ : PacketPoint × (PacketPoint × PacketPoint) => z p))
  have hK : Measurable K := hR.comp hZ
  have hrow' (x : PacketPoint) : (∫⁻ y, K (x, y) ∂ν) ≤ M := by
    have hmeas : Measurable (fun y : PacketPoint × PacketPoint => K (x, y)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_prod _ hmeas.aemeasurable).le.trans (hrow (Function.update z i x))
  have hZswap (x : PacketPoint) (y : PacketPoint × PacketPoint) :
      Z (x, y) = Function.update (Function.update (Function.update z j y.1) l y.2) i x := by
    funext p
    by_cases hpi : p = i
    · subst p
      simp only [Z, Function.update_of_ne hij, Function.update_of_ne hil, Function.update_self]
    by_cases hpj : p = j
    · subst p
      simp only [Z, Function.update_of_ne hjl, Function.update_of_ne hij.symm, Function.update_self]
    by_cases hpl : p = l
    · subst p
      simp only [Z, Function.update_of_ne hil.symm, Function.update_self]
    · simp only [Z, Function.update_of_ne hpi, Function.update_of_ne hpj, Function.update_of_ne hpl]
  have hcol' (y : PacketPoint × PacketPoint) : (∫⁻ x, K (x, y) ∂μ) ≤ M := by
    simp_rw [K, Function.comp_apply, hZswap]
    exact hcol (Function.update (Function.update z j y.1) l y.2)
  have hpair := lintegral_pairing_sq_le_of_schur hK hF hg
    (Filter.Eventually.of_forall hrow') (Filter.Eventually.of_forall hcol')
  have hprod (x : PacketPoint) : (∫⁻ y, K (x, y) * F y ∂ν) =
      ∫⁻ u, ∫⁻ v, R (Function.update (Function.update (Function.update z i x) j u) l v) * F (u, v) ∂μ ∂μ :=
    lintegral_prod _ (((hK.comp (measurable_const.prodMk measurable_id)).mul hF).aemeasurable)
  simpa only [hprod, ← pow_two] using hpair

/-- On a shell triple with largest shell in the held slot, a selected phase
    kernel acts on every two-packet L² coefficient, including nonseparable
    coefficients. Its norm keeps the polynomial tail gain. -/
theorem lintegral_periodicDyadicConvectionTailNorm_tensor_sq_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ {L : ℝ}, 0 ≤ L → ∀ (z : Fin 3 → PacketPoint)
        {R : (Fin 3 → PacketPoint) → ℝ≥0∞}, Measurable R → (∀ q, R q ≤ periodicDyadicConvectionTailNorm L k e q) →
        ∀ {g : PacketPoint → ℝ≥0∞}, Measurable g → ∀ {F : PacketPoint × PacketPoint → ℝ≥0∞}, Measurable F →
        (∫⁻ x, g x * (∫⁻ u, ∫⁻ v,
          R (Function.update (Function.update (Function.update z i x) j u) l v) * F (u, v)
            ∂periodicPacketMeasure ∂periodicPacketMeasure) ∂periodicPacketMeasure) ^ 2 ≤
          ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e / (1 + L) ^ m) ^ 2 *
          (∫⁻ x, g x ^ 2 ∂periodicPacketMeasure) *
          (∫⁻ y, F y ^ 2 ∂(periodicPacketMeasure.prod periodicPacketMeasure)) := by
  obtain ⟨B, hB, h⟩ := lintegral_periodicDyadicConvectionTailNorm_schur m
  refine ⟨B, hB, ?_⟩
  intro k hk e i j l hij hil hjl hj hl L hL z R hR hle g hg F hF
  obtain ⟨hrow, hcol⟩ := h k hk e hij hil hjl hj hl hL
  exact lintegral_periodicPacketTensorPairing_sq_le_of_schur hR hij hil hjl
    (fun q => (lintegral_mono fun u => lintegral_mono fun v => hle _).trans (hrow q))
    (fun q => (lintegral_mono fun x => hle _).trans (hcol q)) z hg hF

/-- On any fixed triple of shells, the absolute off-relation trilinear
    integral is bounded by the product of the three coefficient L² norms
    and a tail of arbitrary polynomial order. -/
theorem lintegral_periodicDyadicConvectionTailNorm_trilinear_sq_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ {L : ℝ}, 0 ≤ L → ∀ (z : Fin 3 → PacketPoint) (f : Fin 3 → PacketPoint → ℝ≥0∞),
        (∀ p, Measurable (f p)) →
        (∫⁻ x, f i x * (∫⁻ u, ∫⁻ v,
          periodicDyadicConvectionTailNorm L k e
            (Function.update (Function.update (Function.update z i x) j u) l v) *
              (f j u * f l v) ∂periodicPacketMeasure ∂periodicPacketMeasure) ∂periodicPacketMeasure) ^ 2 ≤
          ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e / (1 + L) ^ m) ^ 2 *
          (∫⁻ x, f i x ^ 2 ∂periodicPacketMeasure) *
          (∫⁻ u, f j u ^ 2 ∂periodicPacketMeasure) *
          (∫⁻ v, f l v ^ 2 ∂periodicPacketMeasure) := by
  obtain ⟨B, hB, h⟩ := lintegral_periodicDyadicConvectionTailNorm_tensor_sq_le m
  refine ⟨B, hB, ?_⟩
  intro k hk e i j l hij hil hjl hj hl L hL z f hf
  let μ := periodicPacketMeasure
  let ν := μ.prod μ
  let F (p : PacketPoint × PacketPoint) := f j p.1 * f l p.2
  have hF : Measurable F := ((hf j).comp measurable_fst).mul ((hf l).comp measurable_snd)
  have hpair := h k hk e hij hil hjl hj hl hL z
    (measurable_periodicDyadicConvectionTailNorm L k e) (fun q => le_rfl) (hf i) hF
  have hfprod : (∫⁻ y, F y ^ 2 ∂ν) =
      (∫⁻ u, f j u ^ 2 ∂μ) * ∫⁻ v, f l v ^ 2 ∂μ := by
    rw [lintegral_prod _ (hF.pow_const _).aemeasurable]
    simp_rw [F, mul_pow, lintegral_const_mul _ ((hf l).pow_const _)]
    exact lintegral_mul_const _ ((hf j).pow_const _)
  rw [hfprod, ← mul_assoc] at hpair
  exact hpair

private theorem sum_scaled_convection_coefficients_le (S : Finset ℕ) (b : ℕ → ℝ) :
    (∑ n ∈ S, ((2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n)) * b n) ≤
      Real.sqrt 2 * Real.sqrt (∑ n ∈ S, (((2 : ℝ) ^ n) ^ 2 * b n) ^ 2) := by
  let R (n : ℕ) := (2 : ℝ) ^ n
  have hR (n : ℕ) : 0 < R n := by dsimp only [R]; positivity
  have hterm (n : ℕ) : (R n * Real.sqrt (R n)) * b n =
      (1 / Real.sqrt (R n)) * (R n ^ 2 * b n) := by
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff (Real.sqrt_pos.mpr (hR n)).ne',
      show (R n * Real.sqrt (R n) * b n) * Real.sqrt (R n) =
        R n * b n * (Real.sqrt (R n)) ^ 2 by ring, Real.sq_sqrt (hR n).le]
    ring
  have hgeom := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  have hs : (∑ n ∈ S, (1 / Real.sqrt (R n)) ^ 2) ≤ 2 := by
    have hh (n : ℕ) : (1 / Real.sqrt (R n)) ^ 2 = (1 / 2 : ℝ) ^ n := by
      rw [div_pow, one_pow, Real.sq_sqrt (hR n).le, div_pow, one_pow]
    simp_rw [hh]
    exact (hgeom.summable.sum_le_tsum S (fun _ _ => by positivity)).trans_eq (by rw [hgeom.tsum_eq]; norm_num)
  change (∑ n ∈ S, ((R n * Real.sqrt (R n)) * b n)) ≤
    Real.sqrt 2 * Real.sqrt (∑ n ∈ S, (R n ^ 2 * b n) ^ 2)
  simp_rw [hterm]
  exact (Real.sum_mul_le_sqrt_mul_sqrt S (fun n => 1 / Real.sqrt (R n)) (fun n => R n ^ 2 * b n)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _))

/-- Summing the slice weights over the allowed output shells costs at most
    a constant times two square-summed input norms with scale weight R²
    and the unweighted output norm. All three shell sets may be arbitrary
    finite subsets of the nonnegative dyadic scales. -/
theorem sum_periodicDyadicConvectionSliceWeight_le (S₀ S₁ S₂ : Finset ℕ)
    (e : Fin 3 → ComplexVelocity) (b₀ b₁ b₂ : ℕ → ℝ)
    (hb₀ : ∀ n, 0 ≤ b₀ n) (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    (∑ a ∈ S₀, b₀ a * ∑ b ∈ S₁, b₁ b * ∑ c ∈ S₂.filter (fun c => c ≤ max a b + 2),
      periodicDyadicConvectionSliceWeight ![(a : ℤ), (b : ℤ), (c : ℤ)] e * b₂ c) ≤
        (16 * (‖e 0‖ * ‖e 1‖ * ‖e 2‖)) *
          Real.sqrt (∑ a ∈ S₀, (((2 : ℝ) ^ a) ^ 2 * b₀ a) ^ 2) *
          Real.sqrt (∑ b ∈ S₁, (((2 : ℝ) ^ b) ^ 2 * b₁ b) ^ 2) *
          Real.sqrt (∑ c ∈ S₂, b₂ c ^ 2) := by
  let R (n : ℕ) := (2 : ℝ) ^ n
  let A (n : ℕ) := R n * Real.sqrt (R n)
  let E := ‖e 0‖ * ‖e 1‖ * ‖e 2‖
  let M := Real.sqrt (∑ c ∈ S₂, b₂ c ^ 2)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hR (n : ℕ) : 1 ≤ R n := one_le_pow₀ (by norm_num)
  have hR₀ (n : ℕ) : 0 ≤ R n := zero_le_one.trans (hR n)
  have hA (n : ℕ) : R n ≤ A n := by
    have hsqrt : 1 ≤ Real.sqrt (R n) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hR n)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt (hR₀ n)
  have hA₀ (n : ℕ) : 0 ≤ A n := (hR₀ n).trans (hA n)
  have hmax (a b : ℕ) : R (max a b) ≤ max (A a) (A b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact (hA b).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (hA a).trans (le_max_left _ _)
  have hcap (a b : ℕ) :
      (∑ c ∈ S₂.filter (fun c => c ≤ max a b + 2), R c) ≤ 8 * R (max a b) := by
    calc
      _ ≤ ∑ c ∈ Finset.range (max a b + 3), R c := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro c hc
          have := (Finset.mem_filter.mp hc).2
          exact Finset.mem_range.mpr (by omega)
        · exact fun c _ _ => hR₀ c
      _ = (2 : ℝ) ^ (max a b + 3) - 1 := by
        dsimp only [R]
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        norm_num
      _ ≤ 8 * R (max a b) := by dsimp only [R]; rw [pow_add]; norm_num; linarith
  have hunit (c : ℕ) (hc : c ∈ S₂) : b₂ c ≤ M := by
    have hh := Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun c => b₂ c ^ 2) (fun c _ => sq_nonneg (b₂ c)) hc)
    simpa only [Real.sqrt_sq (hb₂ c)] using hh
  have hslice (a b c : ℕ) : periodicDyadicConvectionSliceWeight ![(a : ℤ), (b : ℤ), (c : ℤ)] e ≤
      R c * min (A a) (A b) * E := by
    have h := periodicDyadicConvectionSliceWeight_le ![(a : ℤ), (b : ℤ), (c : ℤ)] e
    change _ ≤ periodicDyadicScale (c : ℤ) *
      min (periodicDyadicScale (a : ℤ) * Real.sqrt (periodicDyadicScale (a : ℤ)))
        (periodicDyadicScale (b : ℤ) * Real.sqrt (periodicDyadicScale (b : ℤ))) * E at h
    simpa only [periodicDyadicScale, zpow_natCast, R, A] using h
  have hsum (a b : ℕ) :
      (∑ c ∈ S₂.filter (fun c => c ≤ max a b + 2),
        periodicDyadicConvectionSliceWeight ![(a : ℤ), (b : ℤ), (c : ℤ)] e * b₂ c) ≤
        8 * E * (A a * A b) * M := by
    have hprod : max (A a) (A b) * min (A a) (A b) = A a * A b := by
      rcases le_total (A a) (A b) with hh | hh
      · rw [max_eq_right hh, min_eq_left hh, mul_comm]
      · rw [max_eq_left hh, min_eq_right hh]
    have hcoef : 0 ≤ min (A a) (A b) * E * M := mul_nonneg (mul_nonneg (le_min (hA₀ a) (hA₀ b)) hE) hM
    calc
      _ ≤ ∑ c ∈ S₂.filter (fun c => c ≤ max a b + 2), R c * (min (A a) (A b) * E * M) := by
        apply Finset.sum_le_sum
        intro c hc
        exact (mul_le_mul (hslice a b c) (hunit c (Finset.mem_filter.mp hc).1) (hb₂ c)
          (by positivity)).trans_eq (by ring)
      _ = (∑ c ∈ S₂.filter (fun c => c ≤ max a b + 2), R c) * (min (A a) (A b) * E * M) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ 8 * R (max a b) * (min (A a) (A b) * E * M) := mul_le_mul_of_nonneg_right (hcap a b) hcoef
      _ ≤ 8 * max (A a) (A b) * (min (A a) (A b) * E * M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmax a b) (by norm_num)) hcoef
      _ = 8 * E * (max (A a) (A b) * min (A a) (A b)) * M := by ring
      _ = _ := by rw [hprod]
  let U := Real.sqrt (∑ a ∈ S₀, (R a ^ 2 * b₀ a) ^ 2)
  let V := Real.sqrt (∑ b ∈ S₁, (R b ^ 2 * b₁ b) ^ 2)
  let D := 8 * E * M
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  calc
    _ ≤ ∑ a ∈ S₀, b₀ a * ∑ b ∈ S₁, b₁ b * (8 * E * (A a * A b) * M) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hsum a b) (hb₁ b)) (hb₀ a)
    _ = ∑ a ∈ S₀, ∑ b ∈ S₁, D * (A a * b₀ a) * (A b * b₁ b) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by dsimp only [D]; ring
    _ = ∑ a ∈ S₀, (D * (A a * b₀ a)) * (∑ b ∈ S₁, A b * b₁ b) :=
      Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = D * (∑ a ∈ S₀, A a * b₀ a) * (∑ b ∈ S₁, A b * b₁ b) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ D * (Real.sqrt 2 * U) * (Real.sqrt 2 * V) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (sum_scaled_convection_coefficients_le S₀ b₀) hD
      · exact sum_scaled_convection_coefficients_le S₁ b₁
      · exact Finset.sum_nonneg fun b _ => mul_nonneg (hA₀ b) (hb₁ b)
      · exact mul_nonneg hD (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by
      change D * (Real.sqrt 2 * U) * (Real.sqrt 2 * V) = 16 * E * U * V * M
      calc
        _ = D * U * V * (Real.sqrt 2) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]; dsimp only [D]; ring

/-- The scale weights in the two input norms of the trilinear estimate are
    controlled by the physical order-two Fourier square sum. -/
theorem tsum_periodicDyadicConvectionInput_power_le_fourier (f : PeriodicSignalL2) :
    (∑' k : ℤ, ENNReal.ofReal (periodicDyadicScale k ^ 4) *
      (∫⁻ z, ‖periodicMultiscaleTransform (fun k => periodicGaussianWindow (periodicDyadicScale k))
        periodicDyadicBandModes periodicDyadicBand f (k, z)‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure)) ≤
      ∑' n, ENNReal.ofReal (frequencyMagnitude n ^ 4) * periodicModePower f n := by
  refine tsum_weighted_periodicMultiscaleTransform_power_le_modes _ periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)) ?_ f ?_
  · intro n
    by_cases hn : n = 0
    · subst n
      simp only [periodicBandWeight, periodicDyadicBandModes_zero_notMem, if_false, tsum_zero, zero_le]
    · exact (tsum_periodicDyadicBandWeight_eq_one hn).le
  · intro k n hn
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (periodicDyadicScale_pos k).le (mem_periodicDyadicBandModes.mp hn).1.le _)

end NavierStokes
