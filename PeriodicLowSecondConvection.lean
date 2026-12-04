import PeriodicFiniteRegistrySource
import PeriodicDyadicInputShellEnergy

/-!
# Signed work with a low differentiated input

Integration by parts in the packet kernel puts the scale weight on the
second input. When that input is below the hull floor and both other
inputs are above it, the two high shells can only interact at bounded
dyadic distance.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

private theorem sum_close_shells_le (H : Finset ℕ) (x y : ℕ → ℝ) :
    (∑ a ∈ H, ∑ c ∈ H.filter (fun c => a ≤ c + 3 ∧ c ≤ a + 3), x a * y c) ≤
      7 * (Real.sqrt (∑ a ∈ H, x a ^ 2) * Real.sqrt (∑ c ∈ H, y c ^ 2)) := by
  let near (a c : ℕ) := a ≤ c + 3 ∧ c ≤ a + 3
  have hcard (a : ℕ) : ((H.filter (near a)).card : ℝ) ≤ 7 := by
    have hsub : H.filter (near a) ⊆ Finset.Icc (a - 3) (a + 3) := by
      intro c hc
      have h := (Finset.mem_filter.mp hc).2
      change a ≤ c + 3 ∧ c ≤ a + 3 at h
      exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast (show (H.filter (near a)).card ≤ 7 by omega)
  have hsum (v : ℕ → ℝ) :
      (∑ a ∈ H, ∑ c ∈ H.filter (near a), v a ^ 2) ≤ 7 * ∑ a ∈ H, v a ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hcard a) (sq_nonneg _)
  have hflip : (∑ a ∈ H, ∑ c ∈ H.filter (near a), y c ^ 2) =
      ∑ c ∈ H, ∑ a ∈ H.filter (near c), y c ^ 2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases h : near a c
    · rw [if_pos h, if_pos (show near c a from and_comm.mp h)]
    · rw [if_neg h, if_neg (fun hc : near c a => h (and_comm.mp hc))]
  let J := (H ×ˢ H).filter (fun i => near i.1 i.2)
  have hJ (F : ℕ × ℕ → ℝ) : (∑ i ∈ J, F i) = ∑ a ∈ H, ∑ c ∈ H.filter (near a), F (a, c) := by
    dsimp only [J]
    simp only [Finset.sum_filter, Finset.sum_product]
  have hX : (∑ i ∈ J, x i.1 ^ 2) ≤ 7 * ∑ a ∈ H, x a ^ 2 := by
    rw [hJ]
    exact hsum x
  have hY : (∑ i ∈ J, y i.2 ^ 2) ≤ 7 * ∑ c ∈ H, y c ^ 2 := by
    rw [hJ, hflip]
    exact hsum y
  calc
    _ = ∑ i ∈ J, x i.1 * y i.2 := (hJ (fun i => x i.1 * y i.2)).symm
    _ ≤ Real.sqrt (∑ i ∈ J, x i.1 ^ 2) * Real.sqrt (∑ i ∈ J, y i.2 ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt J (fun i => x i.1) (fun i => y i.2)
    _ ≤ Real.sqrt (7 * ∑ a ∈ H, x a ^ 2) * Real.sqrt (7 * ∑ c ∈ H, y c ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7)]
      rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

private theorem sum_low_scale_le (L : Finset ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ k ∈ L, (2 : ℝ) ^ k < M) : (∑ k ∈ L, (2 : ℝ) ^ k) ≤ 2 * M := by
  classical
  by_cases he : L.Nonempty
  · let n := L.max' he
    have hn : (2 : ℝ) ^ n < M := hL n (Finset.max'_mem _ _)
    calc
      _ ≤ ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' L k hk)))
          (fun _ _ _ => by positivity)
      _ = (2 : ℝ) ^ (n + 1) - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        norm_num
      _ ≤ 2 * M := by rw [pow_succ]; linarith only [hn]
  · simpa only [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] using mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hM

private theorem sum_low_scale_power_le (L : Finset ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ k ∈ L, (2 : ℝ) ^ k < M) :
    (∑ k ∈ L, ((2 : ℝ) ^ k) ^ 2 * Real.sqrt ((2 : ℝ) ^ k)) ≤ 2 * (M ^ 2 * Real.sqrt M) := by
  calc
    _ ≤ ∑ k ∈ L, (2 : ℝ) ^ k * (M * Real.sqrt M) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hL k hk).le (Real.sqrt_le_sqrt (hL k hk).le) (Real.sqrt_nonneg _) hM)
        (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (sum_low_scale_le L hM hL) (by positivity)).trans_eq (by ring)

/-- The global energy of the lowest shells and the annular first-hit
    cap on the intermediate shells contribute separate terms. -/
theorem sum_lowSecond_shell_cost_le (S : Finset ℕ) {M P energy amplitude : ℝ}
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hEnergy : 0 ≤ energy) (hAmp : 0 ≤ amplitude) :
    let L := S.filter (fun b => (2 : ℝ) ^ b < M)
    let cap (b : ℕ) := if (2 : ℝ) ^ b < P then energy else amplitude / Real.sqrt ((2 : ℝ) ^ b)
    (∑ b ∈ L, ((2 : ℝ) ^ b) ^ 2 * Real.sqrt ((2 : ℝ) ^ b) * cap b) ≤
      2 * (P ^ 2 * Real.sqrt P) * energy + 2 * M ^ 2 * amplitude := by
  classical
  intro L cap
  let R (b : ℕ) := (2 : ℝ) ^ b
  let low := L.filter (fun b => R b < P)
  let mid := L.filter (fun b => ¬ R b < P)
  let f (b : ℕ) := R b ^ 2 * Real.sqrt (R b) * cap b
  have hLow : (∑ b ∈ low, f b) ≤ 2 * (P ^ 2 * Real.sqrt P) * energy := by
    have heq : (∑ b ∈ low, f b) = (∑ b ∈ low, R b ^ 2 * Real.sqrt (R b)) * energy := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb => by dsimp only [f, cap]; rw [if_pos (Finset.mem_filter.mp hb).2]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (sum_low_scale_power_le low hP fun b hb => (Finset.mem_filter.mp hb).2) hEnergy
  have hMid : (∑ b ∈ mid, f b) ≤ 2 * M ^ 2 * amplitude := by
    have heq : (∑ b ∈ mid, f b) = (∑ b ∈ mid, R b ^ 2) * amplitude := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      dsimp only [f, cap]
      rw [if_neg (Finset.mem_filter.mp hb).2]
      have hn : Real.sqrt (R b) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by dsimp only [R]; positivity))
      field_simp [hn]
      dsimp only [R]
      ring
    have hFreq (b : ℕ) (hb : b ∈ mid) : R b < M := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have hSq : (∑ b ∈ mid, R b ^ 2) ≤ 2 * M ^ 2 := calc
      _ ≤ ∑ b ∈ mid, R b * M := Finset.sum_le_sum fun b hb => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hFreq b hb).le (by dsimp only [R]; positivity)
      _ = (∑ b ∈ mid, R b) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right (sum_low_scale_le mid hM hFreq) hM).trans_eq (by ring)
    rw [heq]
    exact mul_le_mul_of_nonneg_right hSq hAmp
  change ∑ b ∈ L, f b ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not L (fun b => R b < P) f]
  exact add_le_add hLow hMid

set_option maxHeartbeats 1000000 in
/-- A low second input and two above-floor inputs admit a signed
    convection bound weighted by the norms in its actual second-input shells. -/
theorem norm_sum_periodicSelectedConvection_low_second_le_shellSum :
    ∃ C ≥ (0 : ℝ), ∀ (H L : Finset ℕ) {M : ℝ}, 0 ≤ M →
      (∀ a ∈ H, M ≤ 4 * (2 : ℝ) ^ a) → (∀ b ∈ L, (2 : ℝ) ^ b < M) →
      ∀ (e : Fin 3 → ComplexVelocity) (F : Fin 3 → ℕ → PeriodicPhaseL2)
        (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ‖∑ a ∈ H, ∑ b ∈ L, ∑ c ∈ H,
        periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e
          ![F 0 a, F 1 b, F 2 c] (w a b c)‖ ≤
        C * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) *
          (∑ b ∈ L, ((2 : ℝ) ^ b) ^ 2 * Real.sqrt ((2 : ℝ) ^ b) * ‖F 1 b‖) *
          (Real.sqrt (∑ a ∈ H, ‖F 0 a‖ ^ 2) * Real.sqrt (∑ c ∈ H, ‖F 2 c‖ ^ 2)) := by
  obtain ⟨C, hC, hterm⟩ := norm_periodicDyadicSelectedConvectionForm_le_second_scale
  refine ⟨7 * C, by positivity, ?_⟩
  intro H L M _hM hH hL e F w hw
  let near (a c : ℕ) := a ≤ c + 3 ∧ c ≤ a + 3
  let E := ‖e 0‖ * ‖e 1‖ * ‖e 2‖
  let W (b : ℕ) := ((2 : ℝ) ^ b) ^ 2 * Real.sqrt ((2 : ℝ) ^ b) * ‖F 1 b‖
  let T (a b c : ℕ) := periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e
    ![F 0 a, F 1 b, F 2 c] (w a b c)
  have hscale (a b : ℕ) (ha : a ∈ H) (hb : b ∈ L) : b ≤ a + 1 := by
    by_contra! hn
    have hp : (2 : ℝ) ^ (a + 2) ≤ (2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hp
    norm_num at hp
    linarith only [hH a ha, hL b hb, hp]
  have hzero (a b c : ℕ) (ha : a ∈ H) (hb : b ∈ L) (hc : c ∈ H) (h : ¬ near a c) : T a b c = 0 := by
    have hab := hscale a b ha hb
    have hcb := hscale c b hc hb
    have hgap : max (b : ℤ) (c : ℤ) + 3 ≤ (a : ℤ) ∨ max (a : ℤ) (b : ℤ) + 3 ≤ (c : ℤ) := by
      dsimp only [near] at h
      omega
    unfold T periodicDyadicSelectedConvectionForm
    apply integral_eq_zero_of_ae
    filter_upwards with z
    change w a b c z * (periodicDyadicConvectionKernel (a : ℤ) (b : ℤ) (c : ℤ)
      z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) * _) = 0
    rcases hgap with hgap | hgap
    · rw [periodicDyadicConvectionKernel_eq_zero_of_scale_gap (Or.inl hgap), zero_mul, mul_zero]
    · rw [periodicDyadicConvectionKernel_eq_zero_of_scale_gap (Or.inr (Or.inr hgap)), zero_mul, mul_zero]
  have hcoeff (a b c : ℕ) : ‖T a b c‖ ≤ (C * E * W b) * (‖F 0 a‖ * ‖F 2 c‖) := by
    have hk (i : Fin 3) : 0 ≤ (![↑a, ↑b, ↑c] : Fin 3 → ℤ) i := by
      fin_cases i <;> exact Int.natCast_nonneg _
    have hh := hterm _ hk e ![F 0 a, F 1 b, F 2 c] (w a b c) (hw a b c)
    change ‖T a b c‖ ≤ C * (periodicDyadicScale (b : ℤ) ^ 2 * Real.sqrt (periodicDyadicScale (b : ℤ))) * E *
      (‖F 0 a‖ * ‖F 1 b‖ * ‖F 2 c‖) at hh
    simp only [periodicDyadicScale, zpow_natCast] at hh
    refine hh.trans_eq ?_
    dsimp only [W]
    ring
  let Q := ∑ a ∈ H, ∑ c ∈ H.filter (near a), ‖F 0 a‖ * ‖F 2 c‖
  have hW : 0 ≤ ∑ b ∈ L, W b := by dsimp only [W]; positivity
  change ‖∑ a ∈ H, ∑ b ∈ L, ∑ c ∈ H, T a b c‖ ≤ _
  calc
    _ ≤ ∑ a ∈ H, ∑ b ∈ L, ∑ c ∈ H, ‖T a b c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
    _ = ∑ a ∈ H, ∑ b ∈ L, ∑ c ∈ H.filter (near a), ‖T a b c‖ := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun c hc => by
        by_cases h : near a c
        · rw [if_pos h]
        · rw [if_neg h, hzero a b c ha hb hc h, norm_zero]
    _ ≤ ∑ a ∈ H, ∑ b ∈ L, ∑ c ∈ H.filter (near a), (C * E * W b) * (‖F 0 a‖ * ‖F 2 c‖) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hcoeff a b c
    _ = C * E * ((∑ b ∈ L, W b) * Q) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, Q]
      ring
    _ ≤ C * E * ((∑ b ∈ L, W b) * (7 *
        (Real.sqrt (∑ a ∈ H, ‖F 0 a‖ ^ 2) * Real.sqrt (∑ c ∈ H, ‖F 2 c‖ ^ 2)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_close_shells_le H (fun a => ‖F 0 a‖) (fun c => ‖F 2 c‖)) hW)
        (by dsimp only [E]; positivity)
    _ = _ := by dsimp only [W, E]; ring

/-- A common low-shell norm bound gives the usual cutoff estimate. -/
theorem norm_sum_periodicSelectedConvection_low_second_le_product :
    ∃ C ≥ (0 : ℝ), ∀ (H L : Finset ℕ) {M : ℝ}, 0 ≤ M →
      (∀ a ∈ H, M ≤ 4 * (2 : ℝ) ^ a) → (∀ b ∈ L, (2 : ℝ) ^ b < M) →
      ∀ (e : Fin 3 → ComplexVelocity) (F : Fin 3 → ℕ → PeriodicPhaseL2)
        (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ b ∈ L, ‖F 1 b‖ ≤ B) →
      ‖∑ a ∈ H, ∑ b ∈ L, ∑ c ∈ H,
        periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e
          ![F 0 a, F 1 b, F 2 c] (w a b c)‖ ≤
        C * (M ^ 2 * Real.sqrt M) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * B *
          (Real.sqrt (∑ a ∈ H, ‖F 0 a‖ ^ 2) * Real.sqrt (∑ c ∈ H, ‖F 2 c‖ ^ 2)) := by
  obtain ⟨C, hC, hwork⟩ := norm_sum_periodicSelectedConvection_low_second_le_shellSum
  refine ⟨2 * C, by positivity, ?_⟩
  intro H L M hM hH hL e F w hw B hB hcap
  let W b := ((2 : ℝ) ^ b) ^ 2 * Real.sqrt ((2 : ℝ) ^ b)
  let X := Real.sqrt (∑ a ∈ H, ‖F 0 a‖ ^ 2) * Real.sqrt (∑ c ∈ H, ‖F 2 c‖ ^ 2)
  let E := ‖e 0‖ * ‖e 1‖ * ‖e 2‖
  have hsum : (∑ b ∈ L, W b * ‖F 1 b‖) ≤ (2 * (M ^ 2 * Real.sqrt M)) * B := by
    calc
      _ ≤ ∑ b ∈ L, W b * B :=
        Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hcap b hb) (by dsimp only [W]; positivity)
      _ = (∑ b ∈ L, W b) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_low_scale_power_le L hM hL) hB
  calc
    _ ≤ C * E * (∑ b ∈ L, W b * ‖F 1 b‖) * X := hwork H L hM hH hL e F w hw
    _ ≤ C * E * ((2 * (M ^ 2 * Real.sqrt M)) * B) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by dsimp only [E]; positivity))
        (by dsimp only [X]; positivity)
    _ = _ := by dsimp only [E, X]; ring

theorem norm_sum_periodicSelectedConvection_low_second :
    ∃ C ≥ (0 : ℝ), ∀ (H L : Finset ℕ) {M : ℝ}, 0 ≤ M →
      (∀ a ∈ H, M ≤ 4 * (2 : ℝ) ^ a) → (∀ b ∈ L, (2 : ℝ) ^ b < M) →
      ∀ (e : Fin 3 → ComplexVelocity) (F : Fin 3 → ℕ → PeriodicPhaseL2)
        (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ b ∈ L, ‖F 1 b‖ ≤ B) →
      ‖∑ a ∈ H, ∑ b ∈ L, ∑ c ∈ H,
        periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e
          ![F 0 a, F 1 b, F 2 c] (w a b c)‖ ≤
        C * (M ^ 2 * Real.sqrt M) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * B *
          ((∑ a ∈ H, ‖F 0 a‖ ^ 2) + ∑ c ∈ H, ‖F 2 c‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := norm_sum_periodicSelectedConvection_low_second_le_product
  refine ⟨C, hC, ?_⟩
  intro H L M hM hH hL e F w hw B hB hlow
  refine (h H L hM hH hL e F w hw B hB hlow).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let X := ∑ a ∈ H, ‖F 0 a‖ ^ 2
  let Y := ∑ c ∈ H, ‖F 2 c‖ ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change Real.sqrt X * Real.sqrt Y ≤ X + Y
  nlinarith only [sq_nonneg (Real.sqrt X - Real.sqrt Y), Real.sq_sqrt hX, Real.sq_sqrt hY, hX, hY]

theorem unmaskedShell_eq_zero_of_modes (k : ℤ) (f : PeriodicSignalL2)
    (hf : ∀ n ∈ periodicDyadicBandModes k, UnitAddTorus.mFourierCoeff f n = 0) :
    periodicDyadicUnmaskedShellCoefficients k f = 0 := by
  unfold periodicDyadicUnmaskedShellCoefficients periodicFourierBand
  rw [show periodicModeSynthesis (periodicDyadicBandModes k)
      (fun n => (periodicDyadicBand k n : ℂ) * UnitAddTorus.mFourierCoeff f n) = 0 by
    unfold periodicModeSynthesis
    exact Finset.sum_eq_zero fun n hn => by dsimp only; rw [hf n hn, mul_zero, zero_smul], map_zero]

theorem sum_unmaskedShell_norm_sq_le (S : Finset ℕ) (f : PeriodicMeanZeroL2) :
    (∑ k ∈ S, ‖periodicDyadicUnmaskedShellCoefficients (k : ℤ) f‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  have h := sqrt_sum_periodicDyadicCoefficient_norm_sq_le 0 S f ‖f‖ (norm_nonneg _)
    (periodicDyadicCoefficientPower_zero_univ f).le
  simp only [pow_zero, one_mul] at h
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq

set_option maxHeartbeats 1450000 in
/-- Use the low shell norms in the signed regional second-input work. -/
theorem norm_periodicDyadicConvectionAnalysisSum_low_second_regional_shellSum :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) {M : ℝ}, 0 ≤ M →
      ∀ (f g v : Fin 3 → PeriodicMeanZeroL2),
      (∀ i n, frequencyMagnitude n ≤ M → UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n = 0) →
      (∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0) →
      (∀ i n, frequencyMagnitude n ≤ M → UnitAddTorus.mFourierCoeff (v i : PeriodicSignalL2) n = 0) →
      ∀ (U : Fin 3 → Set Phase) (hU : ∀ i, MeasurableSet (U i)),
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      (∀ a b c z, w a b c z ≠ 0 → ((a : ℤ), z.1) ∈ U 0 ∧ ((b : ℤ), z.2.1) ∈ U 1 ∧ ((c : ℤ), z.2.2) ∈ U 2) →
      ∀ B : Fin 3 → ℝ, (∀ i, 0 ≤ B i) →
      (∀ i j : Fin 3, periodicDyadicCoefficientPower 0 (U i) (periodicDyadicGaussianIsometry (![f, g, v] i j)) ≤
        ENNReal.ofReal (B i ^ 2)) →
      ∀ cap : ℕ → ℝ,
      (∀ b : ℕ, ((2 : ℝ) ^ b) < M → ∀ j : Fin 3,
        ‖periodicDyadicRegionalShellCoefficients (U 1) (hU 1) (b : ℤ) (g j)‖ ≤ cap b) →
      ‖periodicDyadicConvectionAnalysisSum S ![f, g, v] w‖ ≤
        C * (∑ b ∈ S.filter (fun b => ((2 : ℝ) ^ b) < M),
          ((2 : ℝ) ^ b) ^ 2 * Real.sqrt ((2 : ℝ) ^ b) * cap b) * B 0 * B 2 := by
  obtain ⟨C, hC, hform⟩ := norm_sum_periodicSelectedConvection_low_second_le_shellSum
  obtain ⟨C', _, hslice⟩ := norm_periodicDyadicSelectedConvectionForm_le_second_scale
  refine ⟨27 * C, by positivity, ?_⟩
  intro S M hM f g v hf hg hv U hU w hw hsupport B hB hpower cap hCap
  let H := S.filter (fun k => M ≤ 4 * (2 : ℝ) ^ k)
  let L := S.filter (fun k => (2 : ℝ) ^ k < M)
  let W b := ((2 : ℝ) ^ b) ^ 2 * Real.sqrt ((2 : ℝ) ^ b)
  let K := C * ∑ b ∈ L, W b * cap b
  have hK : 0 ≤ K := by
    refine mul_nonneg hC (Finset.sum_nonneg fun b hb => mul_nonneg (by dsimp only [W]; positivity) ?_)
    exact (norm_nonneg (periodicDyadicRegionalShellCoefficients (U 1) (hU 1) (b : ℤ) (g 0))).trans
      (hCap b (Finset.mem_filter.mp hb).2 0)
  have hsHi (a : ℕ) (ha : a ∉ H) (has : a ∈ S) (u : PeriodicMeanZeroL2)
      (hs : ∀ n, frequencyMagnitude n ≤ M → UnitAddTorus.mFourierCoeff (u : PeriodicSignalL2) n = 0) :
      periodicDyadicUnmaskedShellCoefficients (a : ℤ) u = 0 := by
    have h := lt_of_not_ge fun hh => ha (Finset.mem_filter.mpr ⟨has, hh⟩)
    apply unmaskedShell_eq_zero_of_modes
    intro n hn
    apply hs n
    exact ((mem_periodicDyadicBandModes.mp hn).2.trans_le (le_of_lt (by
      simpa only [periodicDyadicScale, zpow_natCast] using h))).le
  have hsLo (b : ℕ) (hb : b ∉ L) (hbs : b ∈ S) (j : Fin 3) :
      periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j) = 0 := by
    have h := le_of_not_gt fun hh => hb (Finset.mem_filter.mpr ⟨hbs, hh⟩)
    apply unmaskedShell_eq_zero_of_modes
    intro n hn
    have hM' : M ≤ periodicDyadicScale (b : ℤ) := by
      simpa only [periodicDyadicScale, zpow_natCast] using h
    exact hg j n (hM'.trans_lt (mem_periodicDyadicBandModes.mp hn).1)
  let e (i j l : Fin 3) : Fin 3 → ComplexVelocity :=
    ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)]
  let u (i j l : Fin 3) : Fin 3 → PeriodicMeanZeroL2 := ![f i, g j, v l]
  let F (i j l : Fin 3) (k : Fin 3) (b : ℕ) : PeriodicPhaseL2 :=
    periodicDyadicRegionalShellCoefficients (U k) (hU k) (b : ℤ) (u i j l k)
  let T (i j l : Fin 3) (a b c : ℕ) : ℂ :=
    periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] (e i j l)
      ![F i j l 0 a, F i j l 1 b, F i j l 2 c] (w a b c)
  have hTr (i j l : Fin 3) (a b c : ℕ) :
      T i j l a b c = periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] (e i j l)
        ![periodicDyadicUnmaskedShellCoefficients (a : ℤ) (f i), periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j),
          periodicDyadicUnmaskedShellCoefficients (c : ℤ) (v l)] (w a b c) := by
    let k : Fin 3 → ℤ := ![↑a, ↑b, ↑c]
    let x := u i j l
    have hr := periodicDyadicSelectedConvectionForm_regional_shells k (e i j l) x (w a b c) U hU (hsupport a b c)
    have hF : (fun s => periodicDyadicRegionalShellCoefficients (U s) (hU s) (k s) (x s)) =
        ![F i j l 0 a, F i j l 1 b, F i j l 2 c] := by funext s; fin_cases s <;> rfl
    have hx : (fun s => periodicDyadicUnmaskedShellCoefficients (k s) (x s)) =
        ![periodicDyadicUnmaskedShellCoefficients (a : ℤ) (f i), periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j),
          periodicDyadicUnmaskedShellCoefficients (c : ℤ) (v l)] := by funext s; fin_cases s <;> rfl
    rw [hF, hx] at hr
    exact hr
  have hF₀ (i j l s : Fin 3) (a : ℕ)
      (hz : periodicDyadicUnmaskedShellCoefficients (a : ℤ) (u i j l s) = 0) : F i j l s a = 0 := by
    apply norm_le_zero_iff.mp
    dsimp only [F, periodicDyadicRegionalShellCoefficients]
    simpa only [hz, norm_zero] using norm_periodicDyadicRestrictCoefficients_le
      {z | ((a : ℤ), z) ∈ U s} ((hU s).preimage (measurable_const.prodMk measurable_id))
      (periodicDyadicUnmaskedShellCoefficients (a : ℤ) (u i j l s))
  have hT₀ (i j l : Fin 3) (a b c : ℕ)
      (hz : F i j l 0 a = 0 ∨ F i j l 1 b = 0 ∨ F i j l 2 c = 0) : T i j l a b c = 0 := by
    have hk (i : Fin 3) : 0 ≤ (![↑a, ↑b, ↑c] : Fin 3 → ℤ) i := by
      fin_cases i <;> exact Int.natCast_nonneg _
    have h := hslice _ hk (e i j l) ![F i j l 0 a, F i j l 1 b, F i j l 2 c] (w a b c) (hw a b c)
    change ‖T i j l a b c‖ ≤ _ * (‖F i j l 0 a‖ * ‖F i j l 1 b‖ * ‖F i j l 2 c‖) at h
    apply norm_le_zero_iff.mp
    rcases hz with hz | hz | hz <;> simpa only [hz, norm_zero, zero_mul, mul_zero] using h
  have hTs (i j l : Fin 3) :
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, T i j l a b c) =
        ∑ a ∈ H, ∑ b ∈ L, ∑ c ∈ H, T i j l a b c := by
    have hH : H ⊆ S := Finset.filter_subset _ _
    have hL : L ⊆ S := Finset.filter_subset _ _
    calc
      _ = ∑ a ∈ H, ∑ b ∈ S, ∑ c ∈ S, T i j l a b c := by
        symm
        apply Finset.sum_subset hH
        intro a ha han
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          hT₀ i j l a b c (Or.inl (hF₀ i j l 0 a (hsHi a han ha (f i) (hf i))))
      _ = ∑ a ∈ H, ∑ b ∈ L, ∑ c ∈ S, T i j l a b c := by
        apply Finset.sum_congr rfl
        intro a _
        symm
        apply Finset.sum_subset hL
        intro b hb hbn
        exact Finset.sum_eq_zero fun c _ => hT₀ i j l a b c (Or.inr (Or.inl (hF₀ i j l 1 b (hsLo b hbn hb j))))
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        symm
        exact Finset.sum_subset hH fun c hc hcn =>
          hT₀ i j l a b c (Or.inr (Or.inr (hF₀ i j l 2 c (hsHi c hcn hc (v l) (hv l)))))
  have hs (i j l s : Fin 3) (A : Finset ℕ) : Real.sqrt (∑ a ∈ A, ‖F i j l s a‖ ^ 2) ≤ B s := by
    have hp : periodicDyadicCoefficientPower 0 (U s) (periodicDyadicGaussianIsometry (u i j l s)) ≤
        ENNReal.ofReal (B s ^ 2) := by fin_cases s <;> first | exact hpower 0 i | exact hpower 1 j | exact hpower 2 l
    simpa only [F, pow_zero, one_mul] using
      sqrt_sum_periodicDyadicRegionalShellCoefficient_norm_sq_le 0 A (U s) (hU s) (u i j l s) (hB s) hp
  have hPol (i j l : Fin 3) : ‖∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, T i j l a b c‖ ≤ K * (B 0 * B 2) := by
    rw [hTs i j l]
    have h := hform H L hM (fun _ ha => (Finset.mem_filter.mp ha).2) (fun _ hb => (Finset.mem_filter.mp hb).2)
      (e i j l) (F i j l) w hw
    have hWeight : (∑ b ∈ L, W b * ‖F i j l 1 b‖) ≤ ∑ b ∈ L, W b * cap b :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
        (hCap b (Finset.mem_filter.mp hb).2 j) (by dsimp only [W]; positivity)
    have he : ‖e i j l 0‖ * ‖e i j l 1‖ * ‖e i j l 2‖ = 1 := by
      change ‖(Pi.single i (1 : ℂ) : ComplexVelocity)‖ * ‖(Pi.single j (1 : ℂ) : ComplexVelocity)‖ *
        ‖(Pi.single l (1 : ℂ) : ComplexVelocity)‖ = 1
      simp [Pi.norm_single]
    rw [he, mul_one] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight hC) (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hs i j l 0 H) (hs i j l 2 H) (Real.sqrt_nonneg _) (hB 0)) hK
  have hsum : periodicDyadicConvectionAnalysisSum S ![f, g, v] w =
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
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ∑ _ : Fin 3, K * (B 0 * B 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hPol i j l
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K]; ring

/-- A single low-region norm bound gives the usual cutoff estimate. -/
theorem norm_periodicDyadicConvectionAnalysisSum_low_second_regional :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) {M : ℝ}, 0 ≤ M →
      ∀ (f g v : Fin 3 → PeriodicMeanZeroL2),
      (∀ i n, frequencyMagnitude n ≤ M → UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n = 0) →
      (∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0) →
      (∀ i n, frequencyMagnitude n ≤ M → UnitAddTorus.mFourierCoeff (v i : PeriodicSignalL2) n = 0) →
      ∀ (U : Fin 3 → Set Phase), (∀ i, MeasurableSet (U i)) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      (∀ a b c z, w a b c z ≠ 0 → ((a : ℤ), z.1) ∈ U 0 ∧ ((b : ℤ), z.2.1) ∈ U 1 ∧ ((c : ℤ), z.2.2) ∈ U 2) →
      ∀ B : Fin 3 → ℝ, (∀ i, 0 ≤ B i) →
      (∀ i j : Fin 3, periodicDyadicCoefficientPower 0 (U i) (periodicDyadicGaussianIsometry (![f, g, v] i j)) ≤
        ENNReal.ofReal (B i ^ 2)) →
      ‖periodicDyadicConvectionAnalysisSum S ![f, g, v] w‖ ≤ C * (M ^ 2 * Real.sqrt M) * B 0 * B 1 * B 2 := by
  obtain ⟨C, hC, hform⟩ := norm_periodicDyadicConvectionAnalysisSum_low_second_regional_shellSum
  refine ⟨2 * C, by positivity, ?_⟩
  intro S M hM f g v hf hg hv U hU w hw hsupport B hB hpower
  let L := S.filter (fun b => ((2 : ℝ) ^ b) < M)
  let W b := ((2 : ℝ) ^ b) ^ 2 * Real.sqrt ((2 : ℝ) ^ b)
  have hCap (b : ℕ) (_ : ((2 : ℝ) ^ b) < M) (j : Fin 3) :
      ‖periodicDyadicRegionalShellCoefficients (U 1) (hU 1) (b : ℤ) (g j)‖ ≤ B 1 := by
    have h := sqrt_sum_periodicDyadicRegionalShellCoefficient_norm_sq_le 0 {b}
      (U 1) (hU 1) (g j) (hB 1) (hpower 1 j)
    simpa only [Finset.sum_singleton, pow_zero, one_mul, Real.sqrt_sq (norm_nonneg _)] using h
  have hW : (∑ b ∈ L, W b * B 1) ≤ (2 * (M ^ 2 * Real.sqrt M)) * B 1 := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_low_scale_power_le L hM fun b hb => (Finset.mem_filter.mp hb).2) (hB 1)
  calc
    _ ≤ C * (∑ b ∈ L, W b * B 1) * B 0 * B 2 :=
      hform S hM f g v hf hg hv U hU w hw hsupport B hB hpower (fun _ => B 1) hCap
    _ ≤ C * ((2 * (M ^ 2 * Real.sqrt M)) * B 1) * B 0 * B 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hC)
        (hB 0)) (hB 2)
    _ = _ := by ring

/-- The global bound for one localized velocity in both high slots. -/
theorem norm_periodicDyadicConvectionAnalysisSum_low_second :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) {M : ℝ}, 0 ≤ M →
      ∀ (v g : Fin 3 → PeriodicMeanZeroL2),
      (∀ i n, frequencyMagnitude n ≤ M → UnitAddTorus.mFourierCoeff (v i : PeriodicSignalL2) n = 0) →
      (∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ i, ‖g i‖ ≤ B) →
        ‖periodicDyadicConvectionAnalysisSum S ![v, g, v] w‖ ≤
          C * (M ^ 2 * Real.sqrt M) * B * ∑ i : Fin 3, ‖v i‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := norm_periodicDyadicConvectionAnalysisSum_low_second_regional
  refine ⟨C, hC, ?_⟩
  intro S M hM v g hv hg w hw B hB hgnorm
  let V := ∑ i : Fin 3, ‖v i‖ ^ 2
  let R := Real.sqrt V
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR (i : Fin 3) : ‖v i‖ ^ 2 ≤ R ^ 2 := by
    rw [Real.sq_sqrt hV]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
  let D : Fin 3 → ℝ := ![R, B, R]
  have hD (i : Fin 3) : 0 ≤ D i := by fin_cases i <;> first | exact hB | exact Real.sqrt_nonneg _
  have hpow (i j : Fin 3) : periodicDyadicCoefficientPower 0 univ
      (periodicDyadicGaussianIsometry (![v, g, v] i j)) ≤ ENNReal.ofReal (D i ^ 2) := by
    rw [periodicDyadicCoefficientPower_zero_univ]
    apply ENNReal.ofReal_le_ofReal
    fin_cases i
    · exact hR j
    · exact pow_le_pow_left₀ (norm_nonneg _) (hgnorm j) 2
    · exact hR j
  have hm := h S hM v g v hv hg hv (fun _ => univ) (fun _ => MeasurableSet.univ) w hw
    (fun _ _ _ _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩) D hD hpow
  refine hm.trans_eq ?_
  change C * (M ^ 2 * Real.sqrt M) * R * B * R = C * (M ^ 2 * Real.sqrt M) * B * V
  rw [show C * (M ^ 2 * Real.sqrt M) * R * B * R = C * (M ^ 2 * Real.sqrt M) * B * R ^ 2 by ring,
    Real.sq_sqrt hV]

theorem localizedSection_coeff_eq_zero_below_floor
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (M : ℝ) (hM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (i : Fin 3) (n : WaveVector) (hn : frequencyMagnitude n ≤ M) :
    UnitAddTorus.mFourierCoeff (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c i : PeriodicSignalL2) n = 0 := by
  let D := K.biUnion periodicDyadicBandModes
  have hnD : n ∉ D := by
    intro h
    obtain ⟨k, hk, hn'⟩ := Finset.mem_biUnion.mp h
    exact (not_lt_of_ge (hn.trans (hM k hk))) (mem_periodicDyadicBandModes.mp hn').1
  let Q := periodicDyadicAmbientAntiWick a ha ha₁
  have hQ (f : PeriodicSignalL2) : UnitAddTorus.mFourierCoeff (Q f) n = 0 := by
    have h := periodicAmbientAntiWick_eq_finite_synthesis
      (fun k => periodicGaussianWindow (periodicDyadicScale k)) periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hz => tsum_periodicDyadicBandWeight_eq_one hz) a ha ha₁ K haK D
      (fun k hk p hp => Finset.mem_biUnion.mpr ⟨k, hk, hp⟩) f
    change Q f = periodicModeSynthesis D (fun k => UnitAddTorus.mFourierCoeff (Q f) k) at h
    conv_lhs => rw [h]
    rw [mFourierCoeff_periodicModeSynthesis, if_neg hnD]
  change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E
    (fun k => periodicDyadicLerayLocalizedModes E a ha ha₁ c k i)) n = 0
  rw [mFourierCoeff_periodicModeSynthesis]
  split_ifs with hnE <;> try rfl
  rw [periodicDyadicLerayLocalizedModes, if_pos hnE]
  change lerayMode n (fun j => UnitAddTorus.mFourierCoeff
    (Q (periodicModeSynthesis E (fun m => lerayMode m (c m) j))) n) i = 0
  rw [show (fun j => UnitAddTorus.mFourierCoeff
      (Q (periodicModeSynthesis E (fun m => lerayMode m (c m) j))) n) = (0 : ComplexVelocity) from
    funext (fun j => hQ _), lerayMode_zero]
  rfl

set_option maxHeartbeats 1000000 in
/-- The floor contribution with the localized first input is bounded by
    the (5/2)-power of the floor and the localized velocity energy. The
    constant is independent of the retained shell cutoff and selector. -/
theorem exists_floorMixedRegistry_low_second_bound :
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
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      ‖⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ true w c,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ≤
        C * (M ^ 2 * Real.sqrt M) * Real.sqrt (cellEnergy 0 u₀) * ∑ i : Fin 3, ‖v i‖ ^ 2 := by
  obtain ⟨C, hC, hform⟩ := norm_periodicDyadicConvectionAnalysisSum_low_second
  refine ⟨C, hC, ?_⟩
  intro T ν t u₀ u p hu hν ht K M hM hKM S N E hE₀ a ha ha₁ haK w hw hw₁ c D d v
  let F := D.filter (fun n => frequencyMagnitude n ≤ M)
  let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
  let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
  let g := periodicSolenoidalSectionSignal E hE₀ lo
  have hlo : lo = fun n => if n ∈ F then c n else 0 := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [lo, d, F, hn]
  have hFE : F ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hlow (i : Fin 3) : ‖g i‖ ≤ Real.sqrt (cellEnergy 0 u₀) := by
    dsimp only [g]
    rw [hlo]
    exact hu.norm_cutSolenoidalSection_le_initial hν ht F E hE₀ hFE i
  have hlo₀ (n : WaveVector) (hn : M < frequencyMagnitude n) : lo n = 0 := if_neg hn.not_ge
  have hg (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (lo k) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, hlo₀ n hn]
  have hvhi : periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ hi = v :=
    (periodicLerayLocalizedSectionSignal_eq_remove_low_input K E hE₀ M hKM a ha ha₁ haK d).symm
  have hvlo : periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ lo = 0 :=
    periodicLerayLocalizedSectionSignal_eq_zero_of_below_floor K E hE₀ M hKM a ha ha₁ haK lo hlo₀
  have hX : periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v true = ![v, g, v] := by
    simp [periodicMixedInputSignals, hvhi, hvlo, g]
  have h := hu.floorMixedRegistrySourceTest_pairing_low_second ht K M hKM S N E hE₀ a ha ha₁ haK w hw hw₁
  change _ = periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v true) w at h
  rw [h, hX]
  exact hform S hM v g (localizedSection_coeff_eq_zero_below_floor K E hE₀ M hKM a ha ha₁ haK d) hg w hw₁
    (Real.sqrt (cellEnergy 0 u₀)) (Real.sqrt_nonneg _) hlow

set_option maxHeartbeats 800000 in
/-- Mode projection preserves the upper bound by the static mask energy. -/
theorem sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (ha₀ : ∀ z, 0 ≤ a z)
    (c : WaveVector → ComplexVelocity) :
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    (∑ i : Fin 3, ‖v i‖ ^ 2) ≤ ∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re := by
  intro f Q v
  let q (n : WaveVector) (i : Fin 3) := periodicModeFunctional n (Q (f i))
  have hv (n : WaveVector) (hn : n ∈ E) : periodicDyadicLerayLocalizedModes E a ha ha₁ c n = lerayMode n (q n) := by
    rw [periodicDyadicLerayLocalizedModes, if_pos hn]
    rfl
  have hsum (i : Fin 3) : ‖v i‖ ^ 2 = ∑ n ∈ E, ‖lerayMode n (q n) i‖ ^ 2 := by
    change ‖periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E a ha ha₁ c n i)‖ ^ 2 = _
    rw [norm_sq_periodicModeSynthesis]
    exact Finset.sum_congr rfl fun n hn => by rw [hv n hn]
  have hquad (i : Fin 3) : ‖Q (f i)‖ ^ 2 ≤ (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re := by
    unfold Q periodicDyadicAmbientAntiWick
    rw [periodicAmbientAntiWick_apply_meanZero]
    exact @norm_sq_antiWick_le_quadratic PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
      periodicDyadicGaussianIsometry a ha ha₁ ha₀ (f i)
  simp_rw [hsum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ n ∈ E, ∑ i : Fin 3, ‖q n i‖ ^ 2 := Finset.sum_le_sum fun n _ => sum_sq_norm_lerayMode_le n (q n)
    _ = ∑ i : Fin 3, ∑ n ∈ E, ‖q n i‖ ^ 2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (sum_norm_sq_periodicModeFunctional_le E (Q (f i))).trans (hquad i)

set_option maxHeartbeats 2300000 in
/-- The signed low second-input term of the actual masked registry uses
    the kinetic energy of its own differentiated shells. The two high
    slots spend the same static mask's velocity energy. -/
theorem exists_floorMixedRegistry_low_second_shell_energy_bound :
    ∃ C ≥ (0 : ℝ), ∀ {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
      (hu : SolvesOn (before T) ν u₀ u p), t ∈ Ico 0 T →
      ∀ (K : Finset ℤ) (M : ℝ), 0 ≤ M → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
      (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) →
      (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let low (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
      let g := periodicSolenoidalSectionSignal E hE₀ low
      let f := periodicSolenoidalSectionSignal E hE₀ d
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      ∀ cap : ℕ → ℝ,
      (∀ b : ℕ, (2 : ℝ) ^ b < M → ∀ j : Fin 3,
        ‖periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j)‖ ≤ cap b) →
      ‖⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ true w c,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ≤
        C * (∑ b ∈ S.filter (fun b => (2 : ℝ) ^ b < M),
          ((2 : ℝ) ^ b) ^ 2 * Real.sqrt ((2 : ℝ) ^ b) * cap b) *
          ∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re := by
  obtain ⟨C, hC, hForm⟩ := norm_periodicDyadicConvectionAnalysisSum_low_second_regional_shellSum
  refine ⟨C, hC, ?_⟩
  intro T ν t u₀ u p hu ht K M hM hKM S N E hE₀ a ha ha₁ ha₀ haK w hw hw₁ c D d low g f Q cap hCap
  let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  have hlo₀ (n : WaveVector) (hn : M < frequencyMagnitude n) : low n = 0 := if_neg hn.not_ge
  have hg (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (low k) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, hlo₀ n hn]
  have hvhi : periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ hi = v :=
    (periodicLerayLocalizedSectionSignal_eq_remove_low_input K E hE₀ M hKM a ha ha₁ haK d).symm
  have hvlo : periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ low = 0 :=
    periodicLerayLocalizedSectionSignal_eq_zero_of_below_floor K E hE₀ M hKM a ha ha₁ haK low hlo₀
  have hX : periodicMixedInputSignals E hE₀ a ha ha₁ hi low v true = ![v, g, v] := by
    simp [periodicMixedInputSignals, hvhi, hvlo, g]
  have hPair := hu.floorMixedRegistrySourceTest_pairing_low_second ht K M hKM S N E hE₀ a ha ha₁ haK w hw hw₁
  change _ = periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi low v true) w at hPair
  rw [hPair, hX]
  let V := ∑ i : Fin 3, ‖v i‖ ^ 2
  let G := ∑ i : Fin 3, ‖g i‖ ^ 2
  let B : Fin 3 → ℝ := ![Real.sqrt V, Real.sqrt G, Real.sqrt V]
  have hB (i : Fin 3) : 0 ≤ B i := by fin_cases i <;> exact Real.sqrt_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSq (i j : Fin 3) : ‖(![v, g, v] : Fin 3 → Fin 3 → PeriodicMeanZeroL2) i j‖ ^ 2 ≤ B i ^ 2 := by
    fin_cases i
    · change ‖v j‖ ^ 2 ≤ Real.sqrt V ^ 2
      rw [Real.sq_sqrt hV]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ j)
    · change ‖g j‖ ^ 2 ≤ Real.sqrt G ^ 2
      rw [Real.sq_sqrt hG]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖g k‖) (Finset.mem_univ j)
    · change ‖v j‖ ^ 2 ≤ Real.sqrt V ^ 2
      rw [Real.sq_sqrt hV]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ j)
  let U : Fin 3 → Set Phase := fun _ => univ
  have hU (i : Fin 3) : MeasurableSet (U i) := MeasurableSet.univ
  have hPow (i j : Fin 3) : periodicDyadicCoefficientPower 0 (U i)
      (periodicDyadicGaussianIsometry (![v, g, v] i j)) ≤ ENNReal.ofReal (B i ^ 2) := by
    change periodicDyadicCoefficientPower 0 univ _ ≤ _
    rw [periodicDyadicCoefficientPower_zero_univ]
    exact ENNReal.ofReal_le_ofReal (hSq i j)
  have hv := localizedSection_coeff_eq_zero_below_floor K E hE₀ M hKM a ha ha₁ haK d
  have h := hForm S hM v g v hv hg hv U hU w hw₁
    (fun _ _ _ _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩) B hB hPow cap
    (fun b hb j => (norm_periodicDyadicRestrictCoefficients_le {z | ((b : ℤ), z) ∈ U 1}
      ((hU 1).preimage (measurable_const.prodMk measurable_id))
      (periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j))).trans (hCap b hb j))
  let cost := ∑ b ∈ S.filter (fun b => (2 : ℝ) ^ b < M),
    ((2 : ℝ) ^ b) ^ 2 * Real.sqrt ((2 : ℝ) ^ b) * cap b
  have hCost : 0 ≤ cost := Finset.sum_nonneg fun b hb => mul_nonneg (by positivity)
    ((norm_nonneg (periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g 0))).trans
      (hCap b (Finset.mem_filter.mp hb).2 0))
  change _ ≤ C * cost * Real.sqrt V * Real.sqrt V at h
  rw [mul_assoc, ← sq, Real.sq_sqrt hV] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E hE₀ a ha ha₁ ha₀ d)
    (mul_nonneg hC hCost))

set_option maxHeartbeats 2600000 in
/-- Before an intermediate annular energy hit, the signed second-input
    term of the static registry spends the mask's own energy. -/
theorem exists_floorMixedRegistry_low_second_le_annular_frontier :
    ∃ C ≥ (0 : ℝ), ∀ {T ν t P M amplitude : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
      (hu : SolvesOn (before T) ν u₀ u p), 0 ≤ ν → t ∈ Ico 0 T →
      0 ≤ P → 0 ≤ M → 0 ≤ amplitude →
      (∀ b : ℕ, P ≤ (2 : ℝ) ^ b → (2 : ℝ) ^ b < M →
        (2 : ℝ) ^ b * ∑ n ∈ periodicDyadicBandModes (b : ℤ), velocityModeEnergy (fun x => u (x, t)) n ≤
          amplitude ^ 2) →
      ∀ (K : Finset ℤ), (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
      (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) →
      (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let f := periodicSolenoidalSectionSignal E hE₀ d
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      ‖⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ true w c,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ≤
        C * (2 * (P ^ 2 * Real.sqrt P) * Real.sqrt (cellEnergy 0 u₀) + 2 * M ^ 2 * amplitude) *
          ∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re := by
  obtain ⟨C, hC, hWork⟩ := exists_floorMixedRegistry_low_second_shell_energy_bound
  refine ⟨C, hC, ?_⟩
  intro T ν t P M amplitude u₀ u p hu hν ht hP hM hAmp hFront K hKM S N E hE₀ a ha ha₁ ha₀ haK w hw hw₁
    c D d f Q
  let R (b : ℕ) := (2 : ℝ) ^ b
  let w₀ (x : Space) := u (x, t)
  let energy := Real.sqrt (cellEnergy 0 u₀)
  let cap (b : ℕ) := if R b < P then energy else amplitude / Real.sqrt (R b)
  let low (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
  let g := periodicSolenoidalSectionSignal E hE₀ low
  let gate (n : WaveVector) : ℂ := if n ∈ D ∧ frequencyMagnitude n ≤ M then 1 else 0
  have hgate (n : WaveVector) (_ : n ∈ E) : ‖gate n‖ ≤ 1 := by
    by_cases hn : n ∈ D ∧ frequencyMagnitude n ≤ M <;> simp [gate, hn]
  have hlow : low = fun n => gate n • velocityFourierCoeff w₀ n := by
    funext n
    by_cases hn : n ∈ D <;> by_cases hm : frequencyMagnitude n ≤ M <;> simp [low, d, c, gate, w₀, hn, hm]
  have hw₀ := hu.smoothPeriodicSolenoidal_slice ht
  have hSum := velocityModeEnergy_hasSum hw₀.1.continuous hw₀.2.1 0
  have hCap (b : ℕ) (hb : R b < M) (j : Fin 3) :
      ‖periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j)‖ ≤ cap b := by
    have hSq : ‖periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j)‖ ^ 2 ≤
        ∑ n ∈ periodicDyadicBandModes (b : ℤ), velocityModeEnergy w₀ n := by
      dsimp only [g]
      rw [hlow]
      exact norm_sq_periodicDyadicUnmaskedShellCoefficients_le_inputModeEnergy hw₀ E hE₀ gate hgate (b : ℤ) j
    by_cases hSmall : R b < P
    · rw [show cap b = energy from if_pos hSmall]
      have hTotal := ((hSum.summable.sum_le_tsum (periodicDyadicBandModes (b : ℤ))
        (fun n _ => velocityModeEnergy_nonneg w₀ n)).trans_eq hSum.tsum_eq).trans (cellEnergy_le_initial hu hν ht 0)
      exact (Real.le_sqrt (norm_nonneg _) (cellEnergy_nonneg 0 u₀)).mpr (hSq.trans hTotal)
    · have hRb : 0 < R b := by dsimp only [R]; positivity
      rw [show cap b = amplitude / Real.sqrt (R b) from if_neg hSmall]
      apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hAmp (Real.sqrt_nonneg _))).mp
      rw [div_pow, Real.sq_sqrt hRb.le]
      exact hSq.trans ((le_div_iff₀ hRb).mpr (by simpa only [mul_comm] using hFront b (le_of_not_gt hSmall) hb))
  have hPoint := hWork hu ht K M hM hKM S N E hE₀ a ha ha₁ ha₀ haK w hw hw₁ cap hCap
  have hQuad := (Finset.sum_nonneg fun (i : Fin 3) _ =>
    sq_nonneg ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d i‖).trans
      (sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E hE₀ a ha ha₁ ha₀ d)
  exact hPoint.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_lowSecond_shell_cost_le S hM hP (Real.sqrt_nonneg _) hAmp) hC) hQuad)

set_option maxHeartbeats 1000000 in
/-- On the root clock the low second-input work has an arbitrarily small
    coefficient on the static mask energy. The root threshold is chosen
    before the hull, the shell cutoff, and the selector. -/
theorem SolvesOn.exists_recurrent_floor_low_second_small {T ν θ ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hθ : θ < 4 / 5) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
      let M := scale ^ θ
      ∀ t ∈ Ico 0 T, ∀ K : Finset ℤ, (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
      (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) →
      (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let f := periodicSolenoidalSectionSignal E hE₀ d
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      (scale ^ 2)⁻¹ * ‖⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ true w c,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ≤
        ε * ∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re := by
  obtain ⟨C, hC, hwork⟩ := exists_floorMixedRegistry_low_second_bound
  let δ := 2 - θ * (5 / 2)
  let B := C * Real.sqrt (cellEnergy 0 u₀)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hlim : Tendsto (fun scale : ℝ => B * scale ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul B
  obtain ⟨L, hL⟩ := eventually_atTop.mp (((tendsto_order.mp hlim).2 ε hε).mono fun _ h => h.le)
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro scale hscale M t ht K hKM S N E hE₀ a ha ha₁ ha₀ haK w hw hw₁ c D d f Q
  have hp : 0 < scale := zero_lt_one.trans_le ((le_max_left _ _).trans hscale)
  have hM : 0 < M := Real.rpow_pos_of_pos hp _
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  have hfactor : (scale ^ 2)⁻¹ * (M ^ 2 * Real.sqrt M) = scale ^ (-δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast M 2, ← Real.rpow_add hM,
      ← Real.rpow_natCast scale 2, ← Real.rpow_neg hp.le, ← Real.rpow_mul hp.le,
      ← Real.rpow_add hp]
    congr 1
    dsimp only [δ]
    norm_num
    ring
  have henergy := sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E hE₀ a ha ha₁ ha₀ d
  calc
    _ ≤ (scale ^ 2)⁻¹ * (C * (M ^ 2 * Real.sqrt M) * Real.sqrt (cellEnergy 0 u₀) * ∑ i : Fin 3, ‖v i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hwork hu hν ht K M hM.le hKM S N E hE₀ a ha ha₁ haK w hw hw₁) (by positivity)
    _ = (B * scale ^ (-δ)) * ∑ i : Fin 3, ‖v i‖ ^ 2 := by rw [← hfactor]; dsimp only [B]; ring
    _ ≤ ε * ∑ i : Fin 3, ‖v i‖ ^ 2 := mul_le_mul_of_nonneg_right
      (hL scale ((le_max_right _ _).trans hscale)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy hε.le

end NavierStokes
