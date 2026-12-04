import PeriodicLowSecondConvection
import PeriodicLocalizedGradient

/-!
# One-derivative control of the low advecting input

The Fourier triangle relation and the volume of the smaller packet
bands leave one derivative on the output. Summing the other two
indices with a Schur bound gives a constant independent of the retained
shell count and cutoff.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint
local notation "Phase" => PeriodicFramePhase

private noncomputable def dyadicVolumeFactor (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * Real.sqrt ((2 : ℝ) ^ k)

private theorem dyadicVolumeFactor_nonneg (k : ℕ) : 0 ≤ dyadicVolumeFactor k := by
  unfold dyadicVolumeFactor
  positivity

private theorem sum_dyadicVolumeFactor_le (S : Finset ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ k ∈ S, (2 : ℝ) ^ k ≤ M) :
    ∑ k ∈ S, dyadicVolumeFactor k ≤ 2 * (M * Real.sqrt M) := by
  classical
  by_cases hs : S.Nonempty
  · let n := S.max' hs
    have hn := hS n (Finset.max'_mem S hs)
    have hsum : (∑ k ∈ S, (2 : ℝ) ^ k) ≤ 2 * M := by
      calc
        _ ≤ ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S k hk))
          · intro k _ _
            positivity
        _ = (2 : ℝ) ^ (n + 1) - 1 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
          norm_num
        _ ≤ 2 * M := by rw [pow_succ]; linarith only [hn]
    calc
      _ ≤ ∑ k ∈ S, (2 : ℝ) ^ k * Real.sqrt M := Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hS k hk)) (by positivity)
      _ = (∑ k ∈ S, (2 : ℝ) ^ k) * Real.sqrt M := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg M)).trans_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

private def convectionShellTriangle (a b c : ℕ) : Prop :=
  a ≤ max b c + 2 ∧ b ≤ max a c + 2 ∧ c ≤ max a b + 2

private noncomputable def convectionShellWeight (a b c : ℕ) : ℝ := by
  classical
  exact if convectionShellTriangle a b c then
    min (dyadicVolumeFactor a) (min (dyadicVolumeFactor b) (dyadicVolumeFactor c)) else 0

private theorem convectionShellWeight_nonneg (a b c : ℕ) : 0 ≤ convectionShellWeight a b c := by
  unfold convectionShellWeight
  split_ifs
  · exact le_min (dyadicVolumeFactor_nonneg _) (le_min (dyadicVolumeFactor_nonneg _) (dyadicVolumeFactor_nonneg _))
  · exact le_rfl

private theorem convectionShellWeight_swap (a b c : ℕ) :
    convectionShellWeight a b c = convectionShellWeight a c b := by
  classical
  have h : convectionShellTriangle a b c ↔ convectionShellTriangle a c b := by
    dsimp only [convectionShellTriangle]
    rw [max_comm c b]
    exact and_congr_right fun _ => and_comm
  by_cases ht : convectionShellTriangle a b c
  · simp only [convectionShellWeight, if_pos ht, if_pos (h.mp ht), min_comm (dyadicVolumeFactor b) (dyadicVolumeFactor c)]
  · simp only [convectionShellWeight, if_neg ht, if_neg (fun ht' => ht (h.mpr ht'))]

set_option maxHeartbeats 540000 in
private theorem sum_convectionShellWeight_le (S : Finset ℕ) (a b : ℕ) :
    ∑ c ∈ S, convectionShellWeight a b c ≤ 128 * dyadicVolumeFactor a := by
  classical
  by_cases hb : b ≤ a + 2
  · let T := S.filter (fun c => c ≤ a + 4)
    have hsupport (c : ℕ) (hc : c ∈ S) (hn : c ∉ T) : convectionShellWeight a b c = 0 := by
      have hlarge : ¬ c ≤ a + 4 := fun h => hn (Finset.mem_filter.mpr ⟨hc, h⟩)
      have htri : ¬ convectionShellTriangle a b c := by
        intro h
        have hcmax : c ≤ max a b + 2 := h.2.2
        omega
      simp only [convectionShellWeight, if_neg htri]
    calc
      _ = ∑ c ∈ T, convectionShellWeight a b c :=
        (Finset.sum_subset (Finset.filter_subset _ _) hsupport).symm
      _ ≤ ∑ c ∈ T, dyadicVolumeFactor c := by
        apply Finset.sum_le_sum
        intro c _
        unfold convectionShellWeight
        split_ifs
        · exact (min_le_right _ _).trans (min_le_right _ _)
        · exact dyadicVolumeFactor_nonneg _
      _ ≤ 2 * ((16 * (2 : ℝ) ^ a) * Real.sqrt (16 * (2 : ℝ) ^ a)) := by
        apply sum_dyadicVolumeFactor_le T (by positivity)
        intro c hc
        have hca : c ≤ a + 4 := (Finset.mem_filter.mp hc).2
        have hp : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (a + 4) := pow_le_pow_right₀ (by norm_num) hca
        simpa only [pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num, mul_comm] using hp
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
        simp only [show Real.sqrt 16 = 4 by norm_num, dyadicVolumeFactor]
        ring
  · let T := S.filter (fun c => b ≤ c + 2 ∧ c ≤ b + 2)
    have hb' : a + 2 < b := lt_of_not_ge hb
    have hsupport (c : ℕ) (hc : c ∈ S) (hn : c ∉ T) : convectionShellWeight a b c = 0 := by
      have hfar : ¬ (b ≤ c + 2 ∧ c ≤ b + 2) := fun h => hn (Finset.mem_filter.mpr ⟨hc, h⟩)
      have htri : ¬ convectionShellTriangle a b c := by
        intro h
        obtain ⟨_, h₁, h₂⟩ := h
        omega
      simp only [convectionShellWeight, if_neg htri]
    have hcard : (T.card : ℝ) ≤ 5 := by
      have hsub : T ⊆ Finset.Icc (b - 2) (b + 2) := by
        intro c hc
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hc).2
        exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      exact_mod_cast (show T.card ≤ 5 by omega)
    calc
      _ = ∑ c ∈ T, convectionShellWeight a b c :=
        (Finset.sum_subset (Finset.filter_subset _ _) hsupport).symm
      _ ≤ ∑ _c ∈ T, dyadicVolumeFactor a := by
        apply Finset.sum_le_sum
        intro c _
        unfold convectionShellWeight
        split_ifs
        · exact min_le_left _ _
        · exact dyadicVolumeFactor_nonneg _
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard.trans (by norm_num)) (dyadicVolumeFactor_nonneg a)

set_option maxHeartbeats 590000 in
private theorem sum_convectionShellWeight_bilinear_le (S : Finset ℕ) (a : ℕ) (x y : ℕ → ℝ) :
    ∑ b ∈ S, ∑ c ∈ S, convectionShellWeight a b c * (x b * y c) ≤
      (128 * dyadicVolumeFactor a) * Real.sqrt (∑ b ∈ S, x b ^ 2) * Real.sqrt (∑ c ∈ S, y c ^ 2) := by
  let W := convectionShellWeight a
  let Q := 128 * dyadicVolumeFactor a
  let T := S ×ˢ S
  let X (p : ℕ × ℕ) := Real.sqrt (W p.1 p.2) * x p.1
  let Y (p : ℕ × ℕ) := Real.sqrt (W p.1 p.2) * y p.2
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num) (dyadicVolumeFactor_nonneg a)
  have hW (b c : ℕ) : 0 ≤ W b c := convectionShellWeight_nonneg a b c
  have hterm (p : ℕ × ℕ) : X p * Y p = W p.1 p.2 * (x p.1 * y p.2) := by
    dsimp only [X, Y]
    rw [show (Real.sqrt (W p.1 p.2) * x p.1) * (Real.sqrt (W p.1 p.2) * y p.2) =
      Real.sqrt (W p.1 p.2) ^ 2 * (x p.1 * y p.2) by ring,
      Real.sq_sqrt (convectionShellWeight_nonneg _ _ _)]
  have hX : (∑ p ∈ T, X p ^ 2) ≤ Q * ∑ b ∈ S, x b ^ 2 := by
    dsimp only [T]
    rw [Finset.sum_product S S (fun p => X p ^ 2), Finset.mul_sum]
    simp only [X, mul_pow, Real.sq_sqrt (hW _ _), ← Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (sum_convectionShellWeight_le S a b) (sq_nonneg _)
  have hY : (∑ p ∈ T, Y p ^ 2) ≤ Q * ∑ c ∈ S, y c ^ 2 := by
    dsimp only [T]
    rw [Finset.sum_product_right S S (fun p => Y p ^ 2), Finset.mul_sum]
    simp only [Y, mul_pow, Real.sq_sqrt (hW _ _), ← Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (Finset.sum_congr rfl fun b _ => convectionShellWeight_swap a b c).le.trans
      (sum_convectionShellWeight_le S a c)
  calc
    _ = ∑ p ∈ T, X p * Y p := by
      dsimp only [T]
      rw [Finset.sum_product S S (fun p => X p * Y p)]
      simp only [hterm, W]
    _ ≤ Real.sqrt (∑ p ∈ T, X p ^ 2) * Real.sqrt (∑ p ∈ T, Y p ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt T X Y
    _ ≤ Real.sqrt (Q * ∑ b ∈ S, x b ^ 2) * Real.sqrt (Q * ∑ c ∈ S, y c ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hQ, Real.sqrt_mul hQ]
      calc
        _ = Real.sqrt Q ^ 2 * Real.sqrt (∑ b ∈ S, x b ^ 2) * Real.sqrt (∑ c ∈ S, y c ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt hQ]

set_option maxHeartbeats 1050000 in
/-- A low first input in an arbitrary selected form costs the cutoff
    to the power (3/2) and one derivative on the output. -/
theorem norm_sum_periodicSelectedConvection_low_first :
    ∃ C ≥ (0 : ℝ), ∀ (L S : Finset ℕ) {M : ℝ}, 0 ≤ M →
      (∀ a ∈ L, (2 : ℝ) ^ a ≤ M) →
      ∀ (e : Fin 3 → ComplexVelocity) (F : Fin 3 → ℕ → PeriodicPhaseL2)
        (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ a ∈ L, ‖F 0 a‖ ≤ B) →
      ‖∑ a ∈ L, ∑ b ∈ S, ∑ c ∈ S, periodicDyadicSelectedConvectionForm
        ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (w a b c)‖ ≤
        C * (M * Real.sqrt M) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * B *
          Real.sqrt (∑ b ∈ S, ‖F 1 b‖ ^ 2) * Real.sqrt (∑ c ∈ S, ((2 : ℝ) ^ c * ‖F 2 c‖) ^ 2) := by
  obtain ⟨C, hC, hSchur⟩ := enorm_integral_periodicDyadicConvection_selected_le 0
  refine ⟨256 * C, by positivity, ?_⟩
  intro L S M hM hL e F w hw B hB hB0
  let P := ‖e 0‖ * ‖e 1‖ * ‖e 2‖
  let x (b : ℕ) := ‖F 1 b‖
  let y (c : ℕ) := (2 : ℝ) ^ c * ‖F 2 c‖
  let T (a b c : ℕ) := periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e
    ![F 0 a, F 1 b, F 2 c] (w a b c)
  have hterm (a b c : ℕ) (ha : a ∈ L) : ‖T a b c‖ ≤
      (C * P * B) * (convectionShellWeight a b c * (x b * y c)) := by
    classical
    by_cases htri : convectionShellTriangle a b c
    · let k : Fin 3 → ℤ := ![(a : ℤ), (b : ℤ), (c : ℤ)]
      let R : ℝ := (2 : ℝ) ^ c
      let A := min (dyadicVolumeFactor a) (min (dyadicVolumeFactor b) (dyadicVolumeFactor c))
      have hk (i : Fin 3) : 0 ≤ k i := by fin_cases i <;> exact Int.natCast_nonneg _
      have hW₁ : periodicDyadicConvectionSliceWeight k e ≤
          R * min (dyadicVolumeFactor a) (dyadicVolumeFactor b) * P := by
        have h := periodicDyadicConvectionSliceWeight_le k e
        dsimp only [k] at h
        change _ ≤ periodicDyadicScale (c : ℤ) * min
          (periodicDyadicScale (a : ℤ) * Real.sqrt (periodicDyadicScale (a : ℤ)))
          (periodicDyadicScale (b : ℤ) * Real.sqrt (periodicDyadicScale (b : ℤ))) * P at h
        simpa only [periodicDyadicScale, zpow_natCast, R, dyadicVolumeFactor] using h
      have hW₂ : periodicDyadicConvectionSliceWeight k e ≤ R * dyadicVolumeFactor c * P := by
        refine (periodicDyadicConvectionSliceWeight_le_output k e).trans_eq ?_
        change (periodicDyadicScale (c : ℤ) ^ 2 * Real.sqrt (periodicDyadicScale (c : ℤ))) * P = _
        simp only [periodicDyadicScale, zpow_natCast, R, dyadicVolumeFactor]
        ring
      have hP : 0 ≤ P := by dsimp only [P]; positivity
      have hW : periodicDyadicConvectionSliceWeight k e ≤ R * A * P := by
        have hh := le_min hW₁ hW₂
        rw [← min_mul_of_nonneg _ _ hP, ← mul_min_of_nonneg _ _ (by positivity : 0 ≤ R), min_assoc] at hh
        exact hh
      have hbound := hSchur k hk e ![F 0 a, F 1 b, F 2 c] (L := 0) le_rfl (w a b c) (hw a b c)
        (fun z hz => ((periodicDyadicConvectionPhaseDistance_nonneg k ![z.1, z.2.1, z.2.2]).not_gt hz).elim)
      simp only [pow_zero, div_one] at hbound
      have hreal : ‖T a b c‖ ≤ (C * periodicDyadicConvectionSliceWeight k e) * (‖F 0 a‖ * x b * ‖F 2 c‖) := by
        apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC (periodicDyadicConvectionSliceWeight_nonneg _ _))
          (by dsimp only [x]; positivity))).mp
        rw [ofReal_norm, ENNReal.ofReal_mul (mul_nonneg hC (periodicDyadicConvectionSliceWeight_nonneg _ _)),
          ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ENNReal.ofReal_mul (norm_nonneg _)]
        simp only [ofReal_norm]
        exact hbound
      have hRA : 0 ≤ R * A * P :=
        mul_nonneg (mul_nonneg (by positivity) (le_min (dyadicVolumeFactor_nonneg _)
          (le_min (dyadicVolumeFactor_nonneg _) (dyadicVolumeFactor_nonneg _)))) hP
      calc
        _ ≤ (C * (R * A * P)) * (B * x b * ‖F 2 c‖) := hreal.trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hW hC)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB0 a ha) (norm_nonneg _)) (norm_nonneg _))
            (by dsimp only [x]; positivity) (mul_nonneg hC hRA))
        _ = _ := by simp only [convectionShellWeight, if_pos htri, A, R, y]; ring
    · have hzero : T a b c = 0 := by
        have hgap : max (b : ℤ) (c : ℤ) + 3 ≤ (a : ℤ) ∨ max (a : ℤ) (c : ℤ) + 3 ≤ (b : ℤ) ∨
            max (a : ℤ) (b : ℤ) + 3 ≤ (c : ℤ) := by
          dsimp only [convectionShellTriangle] at htri
          omega
        unfold T periodicDyadicSelectedConvectionForm
        apply integral_eq_zero_of_ae
        filter_upwards with z
        change w a b c z * (periodicDyadicConvectionKernel (a : ℤ) (b : ℤ) (c : ℤ)
          z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) * _) = 0
        rw [periodicDyadicConvectionKernel_eq_zero_of_scale_gap hgap, zero_mul, mul_zero]
      simp only [hzero, norm_zero, convectionShellWeight, if_neg htri, zero_mul, mul_zero, le_rfl]
  let X := Real.sqrt (∑ b ∈ S, x b ^ 2)
  let Y := Real.sqrt (∑ c ∈ S, y c ^ 2)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hp : 0 ≤ C * P * B := mul_nonneg (mul_nonneg hC hP) hB
  change ‖∑ a ∈ L, ∑ b ∈ S, ∑ c ∈ S, T a b c‖ ≤ _
  calc
    _ ≤ ∑ a ∈ L, ∑ b ∈ S, ∑ c ∈ S, ‖T a b c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ a ∈ L, ∑ b ∈ S, ∑ c ∈ S, (C * P * B) * (convectionShellWeight a b c * (x b * y c)) :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hterm a _ _ ha
    _ ≤ ∑ a ∈ L, (C * P * B) * ((128 * dyadicVolumeFactor a) * X * Y) := by
      apply Finset.sum_le_sum
      intro a _
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_convectionShellWeight_bilinear_le S a x y) hp
    _ = ((C * P * B) * 128) * ((∑ a ∈ L, dyadicVolumeFactor a) * X * Y) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((C * P * B) * 128) * ((2 * (M * Real.sqrt M)) * X * Y) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp (by norm_num))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sum_dyadicVolumeFactor_le L hM hL) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by dsimp only [P, X, Y, x, y]; ring

set_option maxHeartbeats 1320000 in
/-- A low advecting input gains the measured analysis norms on the
    supporting regions, with one dyadic derivative on the output. -/
theorem norm_periodicDyadicConvectionAnalysisSum_low_first_regional :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) {M : ℝ}, 0 ≤ M →
      ∀ (low g v : Fin 3 → PeriodicMeanZeroL2),
      (∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (low i : PeriodicSignalL2) n = 0) →
      ∀ (U : Fin 3 → Set Phase) (hU : ∀ i, MeasurableSet (U i)),
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      (∀ a b c z, w a b c z ≠ 0 → ((a : ℤ), z.1) ∈ U 0 ∧ ((b : ℤ), z.2.1) ∈ U 1 ∧ ((c : ℤ), z.2.2) ∈ U 2) →
      ∀ B₀ B₁ D : ℝ, 0 ≤ B₀ → 0 ≤ B₁ → 0 ≤ D →
      (∀ i, periodicDyadicCoefficientPower 0 (U 0) (periodicDyadicGaussianIsometry (low i)) ≤ ENNReal.ofReal (B₀ ^ 2)) →
      (∀ i, periodicDyadicCoefficientPower 0 (U 1) (periodicDyadicGaussianIsometry (g i)) ≤ ENNReal.ofReal (B₁ ^ 2)) →
      (∀ i, Real.sqrt (∑ c ∈ S, ((2 : ℝ) ^ c *
        ‖periodicDyadicRegionalShellCoefficients (U 2) (hU 2) (c : ℤ) (v i)‖) ^ 2) ≤ D) →
      ‖periodicDyadicConvectionAnalysisSum S ![low, g, v] w‖ ≤ C * (M * Real.sqrt M) * B₀ * B₁ * D := by
  obtain ⟨C, hC, hform⟩ := norm_sum_periodicSelectedConvection_low_first
  obtain ⟨C', _, hslice⟩ := norm_periodicDyadicSelectedConvectionForm_le_second_scale
  refine ⟨27 * C, by positivity, ?_⟩
  intro S M hM low g v hlow U hU w hw hsupport B₀ B₁ D hB₀ hB₁ hD hlowNorm hgNorm hvNorm
  let L := S.filter (fun a => (2 : ℝ) ^ a ≤ M)
  let e (i j l : Fin 3) : Fin 3 → ComplexVelocity :=
    ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)]
  let u (i j l : Fin 3) : Fin 3 → PeriodicMeanZeroL2 := ![low i, g j, v l]
  let F (i j l k : Fin 3) (b : ℕ) : PeriodicPhaseL2 :=
    periodicDyadicRegionalShellCoefficients (U k) (hU k) (b : ℤ) (u i j l k)
  let T (i j l : Fin 3) (a b c : ℕ) : ℂ :=
    periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] (e i j l)
      ![F i j l 0 a, F i j l 1 b, F i j l 2 c] (w a b c)
  have hTr (i j l : Fin 3) (a b c : ℕ) :
      T i j l a b c = periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] (e i j l)
        ![periodicDyadicUnmaskedShellCoefficients (a : ℤ) (low i), periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j),
          periodicDyadicUnmaskedShellCoefficients (c : ℤ) (v l)] (w a b c) := by
    let k : Fin 3 → ℤ := ![↑a, ↑b, ↑c]
    let x := u i j l
    have hr := periodicDyadicSelectedConvectionForm_regional_shells k (e i j l) x (w a b c) U hU (hsupport a b c)
    have hF : (fun s => periodicDyadicRegionalShellCoefficients (U s) (hU s) (k s) (x s)) =
        ![F i j l 0 a, F i j l 1 b, F i j l 2 c] := by funext s; fin_cases s <;> rfl
    have hx : (fun s => periodicDyadicUnmaskedShellCoefficients (k s) (x s)) =
        ![periodicDyadicUnmaskedShellCoefficients (a : ℤ) (low i), periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j),
          periodicDyadicUnmaskedShellCoefficients (c : ℤ) (v l)] := by funext s; fin_cases s <;> rfl
    rw [hF, hx] at hr
    exact hr
  have hT₀ (i j l : Fin 3) (a b c : ℕ) (ha : a ∈ S) (han : a ∉ L) : T i j l a b c = 0 := by
    have hc : M < (2 : ℝ) ^ a := lt_of_not_ge fun hh => han (Finset.mem_filter.mpr ⟨ha, hh⟩)
    have hM' : M < periodicDyadicScale (a : ℤ) := by
      simpa only [periodicDyadicScale, zpow_natCast] using hc
    have hz : periodicDyadicUnmaskedShellCoefficients (a : ℤ) (low i) = 0 := by
      apply unmaskedShell_eq_zero_of_modes
      intro n hn
      exact hlow i n (hM'.trans (mem_periodicDyadicBandModes.mp hn).1)
    have hF : F i j l 0 a = 0 := by
      apply norm_le_zero_iff.mp
      change ‖periodicDyadicRegionalShellCoefficients (U 0) (hU 0) (a : ℤ) (low i)‖ ≤ 0
      simpa only [periodicDyadicRegionalShellCoefficients, hz, norm_zero] using
        norm_periodicDyadicRestrictCoefficients_le {z | ((a : ℤ), z) ∈ U 0}
          ((hU 0).preimage (measurable_const.prodMk measurable_id)) (periodicDyadicUnmaskedShellCoefficients (a : ℤ) (low i))
    have hk (k : Fin 3) : 0 ≤ (![↑a, ↑b, ↑c] : Fin 3 → ℤ) k := by
      fin_cases k <;> exact Int.natCast_nonneg _
    have h := hslice _ hk (e i j l) ![F i j l 0 a, F i j l 1 b, F i j l 2 c] (w a b c) (hw a b c)
    change ‖T i j l a b c‖ ≤ _ * (‖F i j l 0 a‖ * ‖F i j l 1 b‖ * ‖F i j l 2 c‖) at h
    exact norm_le_zero_iff.mp (by simpa only [hF, norm_zero, zero_mul, mul_zero] using h)
  let Q := C * (M * Real.sqrt M) * B₀
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hPol (i j l : Fin 3) : ‖∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, T i j l a b c‖ ≤ Q * B₁ * D := by
    have hTs : (∑ a ∈ L, ∑ b ∈ S, ∑ c ∈ S, T i j l a b c) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, T i j l a b c := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha han
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => hT₀ i j l a b c ha han
    rw [← hTs]
    have hLow (a : ℕ) (_ : a ∈ L) : ‖F i j l 0 a‖ ≤ B₀ := by
      simpa only [F, u, Matrix.cons_val_zero, Finset.sum_singleton, pow_zero, one_mul, Real.sqrt_sq (norm_nonneg _)] using
        sqrt_sum_periodicDyadicRegionalShellCoefficient_norm_sq_le 0 {a} (U 0) (hU 0) (low i) hB₀ (hlowNorm i)
    have h := hform L S hM (fun _ ha => (Finset.mem_filter.mp ha).2) (e i j l) (F i j l) w hw B₀ hB₀ hLow
    have he : ‖e i j l 0‖ * ‖e i j l 1‖ * ‖e i j l 2‖ = 1 := by
      change ‖(Pi.single i (1 : ℂ) : ComplexVelocity)‖ * ‖(Pi.single j (1 : ℂ) : ComplexVelocity)‖ *
        ‖(Pi.single l (1 : ℂ) : ComplexVelocity)‖ = 1
      simp [Pi.norm_single]
    rw [he, mul_one] at h
    have hg : Real.sqrt (∑ b ∈ S, ‖F i j l 1 b‖ ^ 2) ≤ B₁ := by
      simpa only [F, u, Matrix.cons_val_one, pow_zero, one_mul] using
        sqrt_sum_periodicDyadicRegionalShellCoefficient_norm_sq_le 0 S (U 1) (hU 1) (g j) hB₁ (hgNorm j)
    refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hg hQ) (hvNorm l)
      (Real.sqrt_nonneg _) (mul_nonneg hQ hB₁))
  have hsum : periodicDyadicConvectionAnalysisSum S ![low, g, v] w =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, T i j l a b c := by
    unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    exact (hTr i j l a b c).symm
  rw [hsum]
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ‖∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, T i j l a b c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ∑ _ : Fin 3, Q * B₁ * D :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hPol i j l
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Q]; ring

/-- The estimate with globally measured input and output budgets. -/
theorem norm_periodicDyadicConvectionAnalysisSum_low_first :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) {M : ℝ}, 0 ≤ M →
      ∀ (low g v : Fin 3 → PeriodicMeanZeroL2),
      (∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (low i : PeriodicSignalL2) n = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ∀ B₀ B₁ D : ℝ, 0 ≤ B₀ → 0 ≤ B₁ → 0 ≤ D →
      (∀ i, ‖low i‖ ≤ B₀) → (∀ i, ‖g i‖ ≤ B₁) →
      (∀ i, Real.sqrt (∑ c ∈ S, ((2 : ℝ) ^ c *
        ‖periodicDyadicUnmaskedShellCoefficients (c : ℤ) (v i)‖) ^ 2) ≤ D) →
      ‖periodicDyadicConvectionAnalysisSum S ![low, g, v] w‖ ≤ C * (M * Real.sqrt M) * B₀ * B₁ * D := by
  obtain ⟨C, hC, h⟩ := norm_periodicDyadicConvectionAnalysisSum_low_first_regional
  refine ⟨C, hC, ?_⟩
  intro S M hM low g v hlow w hw B₀ B₁ D hB₀ hB₁ hD hlo hg hv
  refine h S hM low g v hlow (fun _ => univ) (fun _ => MeasurableSet.univ) w hw
    (fun _ _ _ _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩) B₀ B₁ D hB₀ hB₁ hD ?_ ?_ ?_
  · intro i
    rw [periodicDyadicCoefficientPower_zero_univ]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hlo i) 2)
  · intro i
    rw [periodicDyadicCoefficientPower_zero_univ]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hg i) 2)
  · intro i
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)).trans (hv i)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (norm_periodicDyadicRestrictCoefficients_le _ _ _) (by positivity)

theorem sqrt_sum_localized_shellGradient_le (S : Finset ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (d : WaveVector → ComplexVelocity) (i : Fin 3) :
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    Real.sqrt (∑ k ∈ S, ((2 : ℝ) ^ k * ‖periodicDyadicUnmaskedShellCoefficients (k : ℤ) (v i)‖) ^ 2) ≤
      Real.sqrt (∑ n ∈ E, ∑ j : Fin 3, (frequencyMagnitude n * ‖m n j‖) ^ 2) := by
  intro v m
  let castScale : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  apply Real.sqrt_le_sqrt
  have hs := sum_periodicDyadicWeightedCoefficient_norm_sq_le (S.map castScale) E (fun n => m n i) 1
  simp only [Finset.sum_map, castScale, Function.Embedding.coeFn_mk, periodicDyadicScale, pow_one] at hs
  refine hs.trans (Finset.sum_le_sum fun n _ => ?_)
  exact Finset.single_le_sum (fun j _ => sq_nonneg (frequencyMagnitude n * ‖m n j‖)) (Finset.mem_univ i)

theorem periodicDyadicConvectionAnalysisSum_add_second (S : Finset ℕ)
    (f g h v : Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ a b c, Measurable (w a b c)) (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    periodicDyadicConvectionAnalysisSum S ![f, g + h, v] w =
      periodicDyadicConvectionAnalysisSum S ![f, g, v] w + periodicDyadicConvectionAnalysisSum S ![f, h, v] w := by
  let J : Fin 3 → Finset (Fin 2) := ![{0}, Finset.univ, {0}]
  let F : Fin 3 → Fin 2 → Fin 3 → PeriodicMeanZeroL2 := ![fun _ => f, ![g, h], fun _ => v]
  have hwork := periodicDyadicConvectionAnalysisSum_sum_smul S J (fun _ _ => 1) F w hw hw₁
  have hF : (fun i => ∑ x ∈ J i, (1 : ℂ) • F i x) = ![f, g + h, v] := by
    funext i
    fin_cases i <;> simp [J, F, Fin.sum_univ_two]
  rw [hF] at hwork
  simpa [J, F, Fin.sum_univ_two] using hwork

/-- The low-first floor pairing separates the localized transport term
    from the two terms with an unlocalized residual slot. -/
theorem SolvesOn.floorMixedRegistrySourceTest_pairing_split_low_transport {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (K : Finset ℤ) (M : ℝ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
    let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
    let f := periodicSolenoidalSectionSignal E hE₀ d
    let g := periodicSolenoidalSectionSignal E hE₀ lo
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    ⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ false w c,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![g, v, v] w +
      periodicDyadicConvectionAnalysisSum S ![g, f - v, v] w +
      periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v false) w := by
  intro c D d lo hi f g v
  have hlo₀ (n : WaveVector) (hn : M < frequencyMagnitude n) : lo n = 0 := if_neg hn.not_ge
  have hvlo : periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ lo = 0 :=
    periodicLerayLocalizedSectionSignal_eq_zero_of_below_floor K E hE₀ M hKM a ha ha₁ haK lo hlo₀
  have hX : periodicMixedInputSignals E hE₀ a ha ha₁ lo d v false = ![g, f, v] := by
    simp [periodicMixedInputSignals, hvlo, f, g]
  have hPair := hu.floorMixedRegistrySourceTest_pairing ht M S N E hE₀ a ha ha₁ false w hw hw₁
  change _ = periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ lo d v false) w +
    periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v false) w at hPair
  rw [hPair, hX]
  congr 1
  have hwork := periodicDyadicConvectionAnalysisSum_add_second S g v (f - v) v w hw hw₁
  rwa [show v + (f - v) = f by abel] at hwork

set_option maxHeartbeats 1100000 in
/-- The exact floor source pairing with an unlocalized first slot, after
    subtracting the high-first low-second contribution. -/
theorem exists_floorMixedRegistry_low_first_bound :
    ∃ C ≥ (0 : ℝ), ∀ {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
      (hu : SolvesOn (before T) ν u₀ u p), 0 ≤ ν → t ∈ Ico 0 T →
      ∀ (K : Finset ℤ) (M : ℝ), 0 ≤ M → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) →
      (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
      let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
      ‖⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ false w c,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ -
        periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v false) w‖ ≤
        C * (M * Real.sqrt M) * Real.sqrt (cellEnergy 0 u₀) * Real.sqrt (cellEnergy 0 u₀) *
          Real.sqrt (∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2) := by
  obtain ⟨C, hC, hform⟩ := norm_periodicDyadicConvectionAnalysisSum_low_first
  refine ⟨C, hC, ?_⟩
  intro T ν t u₀ u p hu hν ht K M hM hKM S N E hE₀ a ha ha₁ haK w hw hw₁ c D d lo hi v m
  let F := D.filter (fun n => frequencyMagnitude n ≤ M)
  let f := periodicSolenoidalSectionSignal E hE₀ lo
  let g := periodicSolenoidalSectionSignal E hE₀ d
  let B := Real.sqrt (cellEnergy 0 u₀)
  let G := Real.sqrt (∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2)
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hlo : lo = fun n => if n ∈ F then c n else 0 := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [lo, d, F, hn]
  have hf (i : Fin 3) : ‖f i‖ ≤ B := by
    dsimp only [f]
    rw [hlo]
    exact hu.norm_cutSolenoidalSection_le_initial hν ht F E hE₀ ((Finset.filter_subset _ _).trans hDE) i
  have hg (i : Fin 3) : ‖g i‖ ≤ B := hu.norm_cutSolenoidalSection_le_initial hν ht D E hE₀ hDE i
  have hlo₀ (n : WaveVector) (hn : M < frequencyMagnitude n) : lo n = 0 := if_neg hn.not_ge
  have hfs (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (lo k) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, hlo₀ n hn]
  have hvlo : periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ lo = 0 :=
    periodicLerayLocalizedSectionSignal_eq_zero_of_below_floor K E hE₀ M hKM a ha ha₁ haK lo hlo₀
  have hX : periodicMixedInputSignals E hE₀ a ha ha₁ lo d v false = ![f, g, v] := by
    simp [periodicMixedInputSignals, hvlo, f, g]
  have hv (i : Fin 3) : Real.sqrt (∑ k ∈ S,
      ((2 : ℝ) ^ k * ‖periodicDyadicUnmaskedShellCoefficients (k : ℤ) (v i)‖) ^ 2) ≤ G :=
    sqrt_sum_localized_shellGradient_le S E hE₀ a ha ha₁ d i
  have hPair := hu.floorMixedRegistrySourceTest_pairing ht M S N E hE₀ a ha ha₁ false w hw hw₁
  change _ = periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ lo d v false) w +
    periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v false) w at hPair
  rw [hPair, add_sub_cancel_right, hX]
  exact hform S hM f g v hfs w hw₁ B B G (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hf hg hv

set_option maxHeartbeats 1050000 in
/-- With both high slots localized, the low advecting term has a small
    coefficient on the mask energy and the root-scaled output gradient. -/
theorem SolvesOn.exists_recurrent_floor_low_first_localized_small_below {T ν θ ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hθ : θ < 2 / 3) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ M ∈ Set.Icc 0 (scale ^ θ),
      ∀ t ∈ Ico 0 T, ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ z, 0 ≤ a z) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
      let f := periodicSolenoidalSectionSignal E hE₀ d
      let g := periodicSolenoidalSectionSignal E hE₀ lo
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      (scale ^ 2)⁻¹ * ‖periodicDyadicConvectionAnalysisSum S ![g, v, v] w‖ ≤
        ε * ((∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re) +
          (scale ^ 2)⁻¹ * ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2) := by
  obtain ⟨C, hC, hform⟩ := norm_periodicDyadicConvectionAnalysisSum_low_first
  let B := Real.sqrt (cellEnergy 0 u₀)
  let δ := 1 - θ * (3 / 2)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hlim : Tendsto (fun s : ℝ => (C * B) * s ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul (C * B)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (((tendsto_order.mp hlim).2 ε hε).mono fun _ h => h.le)
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro scale hscale M hM t ht S N E hE₀ a ha ha₁ ha₀ w hw c D d lo f g v m Q
  have hp : 0 < scale := zero_lt_one.trans_le ((le_max_left _ _).trans hscale)
  let F := D.filter (fun n => frequencyMagnitude n ≤ M)
  let P := ∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re
  let G := ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2
  have hP := sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E hE₀ a ha ha₁ ha₀ d
  change (∑ i : Fin 3, ‖v i‖ ^ 2) ≤ P at hP
  have hP₀ : 0 ≤ P := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hP
  have hG₀ : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlo : lo = fun n => if n ∈ F then c n else 0 := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [lo, d, F, hn]
  have hg (i : Fin 3) : ‖g i‖ ≤ B := by
    dsimp only [g]
    rw [hlo]
    exact hu.norm_cutSolenoidalSection_le_initial hν ht F E hE₀
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) i
  have hgs (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (lo k) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, lo, hn.not_ge]
  have hv (i : Fin 3) : ‖v i‖ ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq (norm_nonneg (v i))]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)).trans hP)
  have hwork := hform S hM.1 g v v hgs w hw B (Real.sqrt P) (Real.sqrt G)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hg hv
    (sqrt_sum_localized_shellGradient_le S E hE₀ a ha ha₁ d)
  have hfactor : scale⁻¹ * (scale ^ θ * Real.sqrt (scale ^ θ)) = scale ^ (-δ) := by
    rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow]
    calc
      _ = scale ^ (-1 : ℝ) * ((scale ^ θ) ^ (1 : ℝ) * (scale ^ θ) ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add (Real.rpow_pos_of_pos hp θ)]
        dsimp only [δ]
        rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
        congr 1
        ring
  have hprod : Real.sqrt P * (scale⁻¹ * Real.sqrt G) ≤ P + (scale ^ 2)⁻¹ * G := by
    have hsP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP₀
    have hsG : (scale⁻¹ * Real.sqrt G) ^ 2 = (scale ^ 2)⁻¹ * G := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hG₀]
    have hZ : 0 ≤ Real.sqrt P * (scale⁻¹ * Real.sqrt G) := by positivity
    nlinarith only [hsP, hsG, hZ, sq_nonneg (Real.sqrt P - scale⁻¹ * Real.sqrt G)]
  calc
    _ ≤ (scale ^ 2)⁻¹ * (C * (M * Real.sqrt M) * B * Real.sqrt P * Real.sqrt G) :=
      mul_le_mul_of_nonneg_left hwork (by positivity)
    _ ≤ (scale ^ 2)⁻¹ * (C * (scale ^ θ * Real.sqrt (scale ^ θ)) * B * Real.sqrt P * Real.sqrt G) := by
      have hcut := mul_le_mul hM.2 (Real.sqrt_le_sqrt hM.2) (Real.sqrt_nonneg M) (Real.rpow_nonneg hp.le θ)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcut hC) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) (by positivity)
    _ = ((C * B) * scale ^ (-δ)) * (Real.sqrt P * (scale⁻¹ * Real.sqrt G)) := by
      rw [← hfactor, ← inv_pow]
      ring
    _ ≤ ε * (P + (scale ^ 2)⁻¹ * G) := mul_le_mul (hL scale ((le_max_right _ _).trans hscale)) hprod
      (by positivity) hε.le

/-- The root-scale cutoff case of the localized low advecting estimate. -/
theorem SolvesOn.exists_recurrent_floor_low_first_localized_small {T ν θ ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hθ : θ < 2 / 3) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
      let M := scale ^ θ
      ∀ t ∈ Ico 0 T, ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ z, 0 ≤ a z) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
      let f := periodicSolenoidalSectionSignal E hE₀ d
      let g := periodicSolenoidalSectionSignal E hE₀ lo
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      (scale ^ 2)⁻¹ * ‖periodicDyadicConvectionAnalysisSum S ![g, v, v] w‖ ≤
        ε * ((∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re) +
          (scale ^ 2)⁻¹ * ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2) := by
  obtain ⟨Λ, hΛ, hwork⟩ := hu.exists_recurrent_floor_low_first_localized_small_below hν hθ hε
  exact ⟨Λ, hΛ, fun scale hs => hwork scale hs _
    ⟨Real.rpow_nonneg (zero_le_one.trans (hΛ.trans hs)) _, le_rfl⟩⟩

set_option maxHeartbeats 980000 in
/-- The localized low-input term is small on the root time scale in the
    variables of the static mask energy estimate. -/
theorem SolvesOn.exists_recurrent_floor_low_first_localized_diffusion {T ν θ ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hθ : θ < 2 / 3) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∃ A ≥ (0 : ℝ), ∀ order : ℕ, ∃ C ≥ (0 : ℝ), ∀ scale ≥ Λ,
      let M := scale ^ θ
      ∀ t ∈ Ico 0 T, ∀ B : ℝ, ∀ {L : ℝ}, 0 < L →
      ∀ (K : Finset ℤ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ z, 0 ≤ a z) →
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        Real.sqrt (a (k, z)) ≤ B * Real.sqrt (a (k, w))) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
      let f := periodicSolenoidalSectionSignal E hE₀ d
      let g := periodicSolenoidalSectionSignal E hE₀ lo
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let df (i j : Fin 3) := periodicSpectralDerivative E j (f i)
      let energy := ∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re
      let diffusion := ∑ i : Fin 3, ((ENNReal.ofReal B * ENNReal.ofReal A) ^ 2 *
        (∑ j : Fin 3, ENNReal.ofReal (⟪Q (df i j), df i j⟫_ℂ).re) +
        ENNReal.ofReal (C / L ^ order) ^ 2 *
          (∑ j : Fin 3, ∫⁻ y : PacketTorus, ‖df i j y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure))
      ENNReal.ofReal ((scale ^ 2)⁻¹ * ‖periodicDyadicConvectionAnalysisSum S ![g, v, v] w‖) ≤
        ENNReal.ofReal ε * (ENNReal.ofReal energy + ENNReal.ofReal ((scale ^ 2)⁻¹) * (576 * diffusion)) := by
  obtain ⟨Λ, hΛ, hwork⟩ := hu.exists_recurrent_floor_low_first_localized_small hν hθ hε
  obtain ⟨A, hA, hgrad⟩ := exists_periodicLerayLocalizedModes_gradient_le_masked_diffusion
  refine ⟨Λ, hΛ, A, hA, fun order => ?_⟩
  obtain ⟨C, hC, hgrad⟩ := hgrad order
  refine ⟨C, hC, ?_⟩
  intro scale hscale M t ht B L hL K S N E hE₀ a ha ha₁ ha₀ hE haK hnear w hw c D d lo f g v Q df energy diffusion
  let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
  let G := ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2
  have henergy : 0 ≤ energy := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
    (sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E hE₀ a ha ha₁ ha₀ d)
  have hclock : 0 ≤ (scale ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg scale)
  have hb := ENNReal.ofReal_le_ofReal (hwork scale hscale t ht S N E hE₀ a ha ha₁ ha₀ w hw)
  change ENNReal.ofReal ((scale ^ 2)⁻¹ * ‖periodicDyadicConvectionAnalysisSum S ![g, v, v] w‖) ≤
    ENNReal.ofReal (ε * (energy + (scale ^ 2)⁻¹ * G)) at hb
  have hscaleG : ENNReal.ofReal ((scale ^ 2)⁻¹ * G) = ENNReal.ofReal ((scale ^ 2)⁻¹) * ENNReal.ofReal G :=
    ENNReal.ofReal_mul hclock
  rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_add henergy (by dsimp only [G]; positivity),
    hscaleG] at hb
  have hg : ENNReal.ofReal G ≤ 576 * diffusion := hgrad hL B K E hE₀ a ha ha₁ ha₀ hE haK hnear d
  exact hb.trans (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hg)))

end NavierStokes
