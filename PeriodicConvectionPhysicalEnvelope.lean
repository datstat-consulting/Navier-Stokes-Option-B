import PeriodicConvectionSchur
import PeriodicPacketGridSchur

open MeasureTheory

namespace NavierStokes

/-- The spatial and modulation envelope of one polarized packet. -/
noncomputable def periodicConvectionEnvelope (k : ℤ) (z : PacketTorus × WaveVector)
    (x : PacketTorus) : ℝ :=
  1 + periodicDyadicScale k * ‖x - z.1‖ + frequencyMagnitude z.2 / periodicDyadicScale k

theorem periodicConvectionEnvelope_pos (k : ℤ) (z : PacketTorus × WaveVector) (x : PacketTorus) :
    0 < periodicConvectionEnvelope k z x := by
  unfold periodicConvectionEnvelope
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (periodicDyadicScale_pos k).le (norm_nonneg _)))
    (div_nonneg (frequencyMagnitude_nonneg _) (periodicDyadicScale_pos k).le)

set_option maxHeartbeats 3000000 in
/-- One physical integration point controls the three pair separations
    and the modulation defect through the three packet envelopes. -/
theorem one_add_periodicDyadicConvectionPhaseDistance_le_envelope_product
    (k : Fin 3 → ℤ) (z : Fin 3 → PacketTorus × WaveVector) (x : PacketTorus) :
    1 + periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2) ≤
      2 * (periodicConvectionEnvelope (k 0) (z 0) x *
        periodicConvectionEnvelope (k 1) (z 1) x * periodicConvectionEnvelope (k 2) (z 2) x) := by
  let R (a : Fin 3) := periodicDyadicScale (k a)
  let d (a : Fin 3) := R a * ‖x - (z a).1‖
  let f (a : Fin 3) := frequencyMagnitude (z a).2 / R a
  let g (a : Fin 3) := d a + f a
  let Rmax := max (R 0) (max (R 1) (R 2))
  have hR (a : Fin 3) : 0 < R a := periodicDyadicScale_pos _
  have hd (a : Fin 3) : 0 ≤ d a := mul_nonneg (hR a).le (norm_nonneg _)
  have hf (a : Fin 3) : 0 ≤ f a := div_nonneg (frequencyMagnitude_nonneg _) (hR a).le
  have hg (a : Fin 3) : 0 ≤ g a := add_nonneg (hd a) (hf a)
  have hmax (a : Fin 3) : R a ≤ Rmax := by
    fin_cases a
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hp (a b : Fin 3) : min (R a) (R b) * ‖(z b).1 - (z a).1‖ ≤ d a + d b := by
    have hsub : (z b).1 - (z a).1 = (x - (z a).1) + ((z b).1 - x) := by abel
    calc
      _ ≤ min (R a) (R b) * (‖x - (z a).1‖ + ‖x - (z b).1‖) := by
        apply mul_le_mul_of_nonneg_left _ (le_min (hR a).le (hR b).le)
        rw [hsub, norm_sub_rev x (z b).1]
        exact norm_add_le _ _
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have hdefect : frequencyMagnitude ((z 2).2 - (z 0).2 - (z 1).2) / Rmax ≤ f 2 + f 0 + f 1 := by
    have hsum : frequencyMagnitude ((z 2).2 - (z 0).2 - (z 1).2) ≤
        frequencyMagnitude (z 2).2 + frequencyMagnitude (z 0).2 + frequencyMagnitude (z 1).2 :=
      (frequencyMagnitude_sub_le ((z 2).2 - (z 0).2) (z 1).2).trans
        (add_le_add (frequencyMagnitude_sub_le (z 2).2 (z 0).2) le_rfl)
    have hRmax := (hR 0).trans_le (hmax 0)
    have hentry (a : Fin 3) : frequencyMagnitude (z a).2 / Rmax ≤ f a :=
      div_le_div_of_nonneg_left (frequencyMagnitude_nonneg _) (hR a) (hmax a)
    refine (div_le_div_of_nonneg_right hsum hRmax.le).trans ?_
    rw [add_div, add_div]
    exact add_le_add (add_le_add (hentry 2) (hentry 0)) (hentry 1)
  change 1 + (min (R 0) (R 1) * ‖(z 1).1 - (z 0).1‖ +
    min (R 1) (R 2) * ‖(z 2).1 - (z 1).1‖ + min (R 0) (R 2) * ‖(z 2).1 - (z 0).1‖ +
    (frequencyMagnitude ((z 2).2 - (z 0).2 - (z 1).2) / Rmax + f 0 + f 1 + f 2)) ≤
    2 * ((1 + d 0 + f 0) * (1 + d 1 + f 1) * (1 + d 2 + f 2))
  calc
    _ ≤ 2 * (1 + g 0 + g 1 + g 2) := by
      simp only [g]
      linarith only [hp 0 1, hp 1 2, hp 0 2, hdefect]
    _ ≤ _ := by
      have hpoly : 1 + g 0 + g 1 + g 2 ≤ (1 + g 0) * (1 + g 1) * (1 + g 2) := by
        nlinarith only [mul_nonneg (hg 0) (hg 1), mul_nonneg (hg 0) (hg 2), mul_nonneg (hg 1) (hg 2),
          mul_nonneg (mul_nonneg (hg 0) (hg 1)) (hg 2)]
      simpa only [g, ← add_assoc] using mul_le_mul_of_nonneg_left hpoly (by norm_num : 0 ≤ (2 : ℝ))

/-- Integrating three localized physical factors gives the full
    phase-distance decay. The spatial integration can use any one of
    the three shell scales, including the largest. -/
theorem norm_integral_three_periodicConvectionEnvelopes_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ) (z : Fin 3 → PacketTorus × WaveVector) (a : Fin 3)
      (A : Fin 3 → ℝ), (∀ i, 0 ≤ A i) →
      ∀ (f : Fin 3 → PacketTorus → ℂ), (∀ i, Continuous (f i)) →
      (∀ i x, ‖f i x‖ ≤ A i / periodicConvectionEnvelope (k i) (z i) x ^ (m + 8)) →
      ‖∫ x, f 0 x * f 1 x * f 2 x ∂periodicTorusMeasure‖ ≤
        ((2 : ℝ) ^ m * (A 0 * A 1 * A 2) * (B * (1 / periodicDyadicScale (k a)) ^ 3)) /
          (1 + periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)) ^ m := by
  obtain ⟨B, hB, hSchur⟩ := periodicTorus_integral_inversePow_eight_le
  refine ⟨B, hB, ?_⟩
  intro k z a A hA f hf hcap
  let D := periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)
  let p (i : Fin 3) (x : PacketTorus) := periodicConvectionEnvelope (k i) (z i) x
  let w := (1 + D) ^ m
  let R := periodicDyadicScale (k a)
  let g (x : PacketTorus) := 1 + R * ‖x - (z a).1‖
  let b := (2 : ℝ) ^ m * (A 0 * A 1 * A 2)
  have hR : 0 < R := periodicDyadicScale_pos _
  have hg (x : PacketTorus) : 0 < g x := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hR.le (norm_nonneg _))
  have hp (i : Fin 3) (x : PacketTorus) : 0 < p i x := periodicConvectionEnvelope_pos _ _ _
  have hp₁ (i : Fin 3) (x : PacketTorus) : 1 ≤ p i x := by
    dsimp only [p, periodicConvectionEnvelope]
    linarith only [mul_nonneg (periodicDyadicScale_pos (k i)).le (norm_nonneg (x - (z i).1)),
      div_nonneg (frequencyMagnitude_nonneg (z i).2) (periodicDyadicScale_pos (k i)).le]
  have hpG (x : PacketTorus) : g x ≤ p a x := le_add_of_nonneg_right
    (div_nonneg (frequencyMagnitude_nonneg (z a).2) hR.le)
  have hD : 0 ≤ D := periodicDyadicConvectionPhaseDistance_nonneg k z
  have hw : 0 < w := by dsimp only [w]; positivity
  have hb : 0 ≤ b := mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (mul_nonneg (hA 0) (hA 1)) (hA 2))
  have hpoint (x : PacketTorus) : w * ‖f 0 x * f 1 x * f 2 x‖ ≤ b * (1 / g x ^ (8 : ℕ)) := by
    have hgeom : 1 + D ≤ 2 * (p 0 x * p 1 x * p 2 x) :=
      one_add_periodicDyadicConvectionPhaseDistance_le_envelope_product k z x
    have hprod : g x ^ 8 ≤ p 0 x ^ 8 * p 1 x ^ 8 * p 2 x ^ 8 := by
      have h₀ (i : Fin 3) : 1 ≤ p i x ^ 8 := one_le_pow₀ (hp₁ i x)
      have h₁ : g x ^ 8 ≤ p a x ^ 8 := pow_le_pow_left₀ (hg x).le (hpG x) _
      refine h₁.trans ?_
      fin_cases a
      · exact (le_mul_of_one_le_right (by positivity) (h₀ 1)).trans
          (le_mul_of_one_le_right (by positivity) (h₀ 2))
      · exact (le_mul_of_one_le_left (by positivity) (h₀ 0)).trans
          (le_mul_of_one_le_right (by positivity) (h₀ 2))
      · exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (h₀ 0) (h₀ 1))
    have hcap_nonneg (i : Fin 3) : 0 ≤ A i / p i x ^ (m + 8) :=
      div_nonneg (hA i) (pow_nonneg (hp i x).le _)
    have hnorm := mul_le_mul (mul_le_mul (hcap 0 x) (hcap 1 x) (norm_nonneg _)
      (hcap_nonneg 0)) (hcap 2 x) (norm_nonneg _) (mul_nonneg (hcap_nonneg 0) (hcap_nonneg 1))
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (2 * (p 0 x * p 1 x * p 2 x)) ^ m *
          (A 0 / p 0 x ^ (m + 8) * (A 1 / p 1 x ^ (m + 8)) * (A 2 / p 2 x ^ (m + 8))) :=
        mul_le_mul (pow_le_pow_left₀ (by dsimp only [D] at hD ⊢; linarith) hgeom m) hnorm
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
          (pow_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hp 0 x).le (hp 1 x).le) (hp 2 x).le)) _)
      _ = b / (p 0 x ^ 8 * p 1 x ^ 8 * p 2 x ^ 8) := by
        dsimp only [b]
        rw [pow_add, pow_add, pow_add, mul_pow, mul_pow, mul_pow]
        field_simp [(hp 0 x).ne', (hp 1 x).ne', (hp 2 x).ne']
      _ ≤ _ := by rw [mul_one_div]; exact div_le_div_of_nonneg_left hb (pow_pos (hg x) _) hprod
  have htest : Continuous (fun x => b * (1 / g x ^ (8 : ℕ))) :=
    continuous_const.mul (continuous_const.div
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).norm)).pow _)
      (fun x => (pow_pos (hg x) _).ne'))
  have htestInt : Integrable (fun x => b * (1 / g x ^ (8 : ℕ))) periodicTorusMeasure :=
    htest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfieldInt : Integrable (fun x => w * ‖f 0 x * f 1 x * f 2 x‖) periodicTorusMeasure :=
    (continuous_const.mul (((hf 0).mul (hf 1)).mul (hf 2)).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (le_div_iff₀ hw).mpr
  calc
    _ ≤ (∫ x, ‖f 0 x * f 1 x * f 2 x‖ ∂periodicTorusMeasure) * w :=
      mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hw.le
    _ = ∫ x, w * ‖f 0 x * f 1 x * f 2 x‖ ∂periodicTorusMeasure := by rw [integral_const_mul, mul_comm]
    _ ≤ ∫ x, b * (1 / g x ^ (8 : ℕ)) ∂periodicTorusMeasure := integral_mono hfieldInt htestInt hpoint
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hSchur hR (z a).1) hb

end NavierStokes
