import PeriodicDyadicBands
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Discrete sampling of periodic coherent packets

A translation grid resolves the differences of the finitely many Fourier
frequencies in each band. The discrete character sum then gives the same
orthogonality as normalized Haar measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace NavierStokes

abbrev PeriodicPacketGrid (N : ℕ) := Fin 3 → ZMod N

noncomputable def periodicPacketGridPoint {N : ℕ} (x : PeriodicPacketGrid N) : PacketTorus :=
  torusPoint (fun i => ((x i).val : ℝ) / N)

private def periodicGridDot {N : ℕ} (n : WaveVector) : PeriodicPacketGrid N →+ ZMod N where
  toFun x := ∑ i, (n i : ZMod N) * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

private theorem mFourier_periodicPacketGridPoint {N : ℕ} [NeZero N]
    (n : WaveVector) (x : PeriodicPacketGrid N) :
    UnitAddTorus.mFourier n (periodicPacketGridPoint x) = ZMod.stdAddChar (periodicGridDot n x) := by
  change UnitAddTorus.mFourier n (fun i => ((((x i).val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)) = _
  rw [← modeCharacter_eq_mFourier, modeCharacter, modePhase_apply, Complex.exp_sum]
  have hval (i : Fin 3) : x i = (((x i).val : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  change _ = ZMod.stdAddChar (∑ i, (n i : ZMod N) * x i)
  have hp (S : Finset (Fin 3)) :
      ZMod.stdAddChar (∑ i ∈ S, (n i : ZMod N) * x i) =
        ∏ i ∈ S, ZMod.stdAddChar ((n i : ZMod N) * x i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
  rw [hp]
  apply Finset.prod_congr rfl
  intro i _
  conv_rhs => rw [hval i, ← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  unfold frequencyUnit
  ring

private theorem periodicGridDot_eq_zero_iff {N : ℕ} (n : WaveVector) :
    periodicGridDot (N := N) n = 0 ↔ ∀ i, (n i : ZMod N) = 0 := by
  classical
  refine ⟨fun h i => ?_, fun h => AddMonoidHom.ext fun x => by simp [periodicGridDot, h]⟩
  have he (j : Fin 3) : periodicGridDot (N := N) n (Pi.single j 1) = (n j : ZMod N) := by
    change (∑ i, (n i : ZMod N) * (Pi.single j 1 : PeriodicPacketGrid N) i) = (n j : ZMod N)
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  rw [← he i, h]
  rfl

theorem sum_mFourier_periodicPacketGrid {N : ℕ} [NeZero N] (n : WaveVector) :
    (∑ x : PeriodicPacketGrid N, UnitAddTorus.mFourier n (periodicPacketGridPoint x)) =
      if ∀ i, (n i : ZMod N) = 0 then (N : ℂ) ^ 3 else 0 := by
  classical
  let χ : AddChar (PeriodicPacketGrid N) ℂ := ZMod.stdAddChar.compAddMonoidHom (periodicGridDot n)
  have hχ : χ = 0 ↔ ∀ i, (n i : ZMod N) = 0 := by
    rw [← periodicGridDot_eq_zero_iff]
    constructor
    · intro h
      apply AddMonoidHom.ext
      intro x
      apply ZMod.injective_stdAddChar
      change χ x = ZMod.stdAddChar (0 : ZMod N)
      rw [h]
      simp
    · intro h
      ext x
      simp [χ, h]
  simp only [mFourier_periodicPacketGridPoint]
  change (∑ x, χ x) = _
  simp only [AddChar.sum_eq_ite, hχ, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]

/-- The torus grid exactly integrates the square of a trigonometric
    polynomial when distinct band frequencies have distinct residues. -/
theorem sum_sq_periodicPacketGrid_fourier {N : ℕ} [NeZero N] (S : Finset WaveVector)
    (hS : Set.InjOn (fun n : WaveVector => fun i => (n i : ZMod N)) S) (c : WaveVector → ℂ) :
    (∑ x : PeriodicPacketGrid N, ‖∑ n ∈ S, c n * UnitAddTorus.mFourier n (periodicPacketGridPoint x)‖ ^ 2) =
      (N : ℝ) ^ 3 * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  let χ (m : WaveVector) (x : PeriodicPacketGrid N) := UnitAddTorus.mFourier m (periodicPacketGridPoint x)
  have horth (n m : WaveVector) (hn : n ∈ S) (hm : m ∈ S) :
      (∑ x, χ (n - m) x) = if n = m then (N : ℂ) ^ 3 else 0 := by
    rw [show (∑ x, χ (n - m) x) = _ from sum_mFourier_periodicPacketGrid (n - m)]
    have h : (∀ i, ((n - m) i : ZMod N) = 0) ↔ n = m := by
      simp only [Pi.sub_apply, Int.cast_sub, sub_eq_zero]
      exact ⟨fun h => hS hn hm (funext h), fun h => by subst m; exact fun _ => rfl⟩
    simp only [h]
  have hprod (n m : WaveVector) (x : PeriodicPacketGrid N) :
      (c n * χ n x) * (starRingEnd ℂ) (c m * χ m x) =
      (c n * (starRingEnd ℂ) (c m)) * χ (n - m) x := by
    simp only [map_mul, χ, ← UnitAddTorus.mFourier_neg, sub_eq_add_neg, UnitAddTorus.mFourier_add]
    ring
  apply Complex.ofReal_injective
  push_cast
  have hnorm (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.mul_conj]
  simp only [hnorm]
  calc
    _ = ∑ x, ∑ n ∈ S, ∑ m ∈ S, (c n * (starRingEnd ℂ) (c m)) * χ (n - m) x := by
      change (∑ x, (∑ n ∈ S, c n * χ n x) * (starRingEnd ℂ) (∑ m ∈ S, c m * χ m x)) = _
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, hprod]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n ∈ S, ∑ m ∈ S, (c n * (starRingEnd ℂ) (c m)) * (∑ x, χ (n - m) x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ n ∈ S, (N : ℂ) ^ 3 * (c n * (starRingEnd ℂ) (c n)) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_eq_single_of_mem n hn]
      · rw [horth n n hn hn, if_pos rfl]
        ring
      · intro m hm hmn
        rw [horth n m hn hm, if_neg hmn.symm, mul_zero]
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem waveBox_injOn_periodicGrid (B : ℕ) :
    Set.InjOn (fun n : WaveVector => fun i => (n i : ZMod (2 * B + 1))) (waveBox B) := by
  intro n hn m hm he
  funext i
  have hni := (mem_waveBox.mp hn) i
  have hmi := (mem_waveBox.mp hm) i
  have hni' : |n i| ≤ (B : ℤ) := by exact_mod_cast hni
  have hmi' : |m i| ≤ (B : ℤ) := by exact_mod_cast hmi
  have hd : ((2 * B + 1 : ℕ) : ℤ) ∣ n i - m i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, show (n i : ZMod (2 * B + 1)) = (m i : ZMod (2 * B + 1)) from congrFun he i, sub_self]
  have hlt : (n i - m i).natAbs < ((2 * B + 1 : ℕ) : ℤ).natAbs := by
    obtain ⟨hnlo, hnhi⟩ := abs_le.mp hni'
    obtain ⟨hmlo, hmhi⟩ := abs_le.mp hmi'
    omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)

/-- The grid side length resolves every Fourier difference in the shell. -/
noncomputable def periodicDyadicGridSize (k : ℤ) : ℕ :=
  2 * ⌈4 * periodicDyadicScale k / (2 * Real.pi)⌉₊ + 1

instance (k : ℤ) : NeZero (periodicDyadicGridSize k) := ⟨by unfold periodicDyadicGridSize; omega⟩

theorem periodicDyadicBand_injOn_periodicGrid (k : ℤ) :
    Set.InjOn (fun n : WaveVector => fun i => (n i : ZMod (periodicDyadicGridSize k))) (periodicDyadicBandModes k) :=
  (waveBox_injOn_periodicGrid _).mono fun _ hn => (Finset.mem_filter.mp hn).1

theorem periodicDyadicGridSize_bounds (k : ℤ) (hk : 1 ≤ periodicDyadicScale k) :
    (8 / (2 * Real.pi)) * periodicDyadicScale k ≤ (periodicDyadicGridSize k : ℝ) ∧
      (periodicDyadicGridSize k : ℝ) ≤ (8 / (2 * Real.pi) + 3) * periodicDyadicScale k := by
  let R := periodicDyadicScale k
  have hR : 0 ≤ 4 * R / (2 * Real.pi) := by dsimp only [R]; positivity [periodicDyadicScale_pos k]
  have hlo := Nat.le_ceil (4 * R / (2 * Real.pi))
  have hhi := Nat.ceil_lt_add_one hR
  change (8 / (2 * Real.pi)) * R ≤ ((2 * ⌈4 * R / (2 * Real.pi)⌉₊ + 1 : ℕ) : ℝ) ∧
    ((2 * ⌈4 * R / (2 * Real.pi)⌉₊ + 1 : ℕ) : ℝ) ≤ (8 / (2 * Real.pi) + 3) * R
  push_cast
  constructor
  · linarith [show (8 / (2 * Real.pi)) * R = 2 * (4 * R / (2 * Real.pi)) by ring]
  · nlinarith [show (8 / (2 * Real.pi)) * R = 2 * (4 * R / (2 * Real.pi)) by ring]

/-- Normalized evaluation of the banded coherent-packet transform at a grid
    center, retaining its original modulation and window. -/
noncomputable def periodicDiscreteBandTransform {N : ℕ} (g : C(PacketTorus, ℂ))
    (S : Finset WaveVector) (p : WaveVector → ℝ) (f : PeriodicSignalL2)
    (z : PeriodicPacketGrid N × WaveVector) : ℂ :=
  ((Real.sqrt ((N : ℝ) ^ 3))⁻¹ : ℂ) *
    centeredPeriodicPacketTransform g (periodicFourierBand S p f) (periodicPacketGridPoint z.1, z.2)

theorem periodicDiscreteBandTransform_eq_inner {N : ℕ} (g : C(PacketTorus, ℂ))
    (S : Finset WaveVector) (p : WaveVector → ℝ) (f : PeriodicSignalL2)
    (z : PeriodicPacketGrid N × WaveVector) :
    periodicDiscreteBandTransform g S p f z =
      ⟪((Real.sqrt ((N : ℝ) ^ 3))⁻¹ : ℂ) • periodicBandedPacketAtom g S p
        (periodicPacketGridPoint z.1, z.2), f⟫_ℂ := by
  rw [periodicDiscreteBandTransform, centeredPeriodicPacketTransform_band_eq_inner_atom,
    inner_smul_left, map_inv₀, Complex.conj_ofReal]

private theorem centeredPeriodicPacketTransform_band_eq_sum (g : C(PacketTorus, ℂ))
    (S : Finset WaveVector) (p : WaveVector → ℝ) (f : PeriodicSignalL2) (x : PacketTorus) (q : WaveVector) :
    centeredPeriodicPacketTransform g (periodicFourierBand S p f) (x, q) =
      ∑ n ∈ S, ((p n : ℂ) * UnitAddTorus.mFourierCoeff f n *
        (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff g (n - q))) * UnitAddTorus.mFourier n x := by
  rw [centeredPeriodicPacketTransform_eq_inner_atom, periodicFourierBand, periodicModeSynthesis, inner_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [inner_smul_right, ← inner_conj_symm, ← mFourierCoeff_eq_inner_basis]
  rw [periodicContinuousSignal, UnitAddTorus.mFourierCoeff_toLp, mFourierCoeff_centeredPeriodicPacketAtom]
  simp only [map_mul, ← UnitAddTorus.mFourier_neg, neg_neg]
  ring

private theorem sum_sq_periodicDiscreteBandTransform {N : ℕ} [NeZero N] (g : C(PacketTorus, ℂ))
    (S : Finset WaveVector) (hS : Set.InjOn (fun n : WaveVector => fun i => (n i : ZMod N)) S)
    (p : WaveVector → ℝ) (f : PeriodicSignalL2) (q : WaveVector) :
    (∑ x : PeriodicPacketGrid N, ‖periodicDiscreteBandTransform g S p f (x, q)‖ₑ ^ (2 : ℕ)) =
      ∑ n ∈ S, periodicBandWeight S p n * periodicModePower f n *
        ‖UnitAddTorus.mFourierCoeff g (n - q)‖ₑ ^ (2 : ℕ) := by
  classical
  let c (n : WaveVector) := (p n : ℂ) * UnitAddTorus.mFourierCoeff f n *
    (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff g (n - q))
  have hN : 0 < (N : ℝ) ^ 3 := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _
  have hsum :
      (∑ x : PeriodicPacketGrid N, ‖periodicDiscreteBandTransform g S p f (x, q)‖ ^ 2) =
        ∑ n ∈ S, ‖c n‖ ^ 2 := by
    simp only [periodicDiscreteBandTransform, centeredPeriodicPacketTransform_band_eq_sum,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← Finset.mul_sum]
    change (Real.sqrt ((N : ℝ) ^ 3))⁻¹ ^ 2 *
      (∑ x : PeriodicPacketGrid N, ‖∑ n ∈ S, c n * UnitAddTorus.mFourier n (periodicPacketGridPoint x)‖ ^ 2) = _
    rw [sum_sq_periodicPacketGrid_fourier S hS c, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel_left₀ hN.ne']
  calc
    _ = ENNReal.ofReal (∑ x : PeriodicPacketGrid N, ‖periodicDiscreteBandTransform g S p f (x, q)‖ ^ 2) := by
      simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]
    _ = _ := by
      rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [c, periodicBandWeight, if_pos hn, periodicModePower, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_conj, mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]

theorem tsum_sq_periodicDiscreteBandTransform {N : ℕ} [NeZero N] (g : C(PacketTorus, ℂ))
    (hg : (∫⁻ y : PacketTorus, ‖g y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (S : Finset WaveVector) (hS : Set.InjOn (fun n : WaveVector => fun i => (n i : ZMod N)) S)
    (p : WaveVector → ℝ) (f : PeriodicSignalL2) :
    (∑' z : PeriodicPacketGrid N × WaveVector, ‖periodicDiscreteBandTransform g S p f z‖ₑ ^ (2 : ℕ)) =
      ∑' n, periodicBandWeight S p n * periodicModePower f n := by
  classical
  have hw (n : WaveVector) : (∑' q : WaveVector, ‖UnitAddTorus.mFourierCoeff g (n - q)‖ₑ ^ (2 : ℕ)) = 1 := by
    refine ((Equiv.subLeft n).tsum_eq (fun q => ‖UnitAddTorus.mFourierCoeff g q‖ₑ ^ (2 : ℕ))).trans ?_
    exact (lintegral_sq_periodicContinuous_eq_modes g).symm.trans hg
  let W (n q : WaveVector) := periodicBandWeight S p n * periodicModePower f n *
    ‖UnitAddTorus.mFourierCoeff g (n - q)‖ₑ ^ (2 : ℕ)
  rw [ENNReal.tsum_prod']
  rw [ENNReal.tsum_comm]
  simp only [tsum_fintype, sum_sq_periodicDiscreteBandTransform g S hS p f]
  change (∑' q, ∑ n ∈ S, W n q) = _
  have hzero (n : WaveVector) (hn : n ∉ S) (q : WaveVector) : W n q = 0 := by
    simp [W, periodicBandWeight, hn]
  have hsection (q : WaveVector) : (∑ n ∈ S, W n q) = ∑' n, W n q :=
    (tsum_eq_sum (s := S) fun n hn => hzero n hn q).symm
  simp only [hsection]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun n => by simp only [W, ENNReal.tsum_mul_left, hw, mul_one]

abbrev PeriodicDiscretePhase (N : ℤ → ℕ) := Σ k : ℤ, PeriodicPacketGrid (N k) × WaveVector

noncomputable def periodicDiscreteMultiscaleTransform (N : ℤ → ℕ)
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (f : PeriodicSignalL2) (z : PeriodicDiscretePhase N) : ℂ :=
  periodicDiscreteBandTransform (g z.1) (S z.1) (p z.1) f z.2

private theorem ofReal_norm_sq_periodicSignal_eq_modes (f : PeriodicSignalL2) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∑' n, periodicModePower f n := by
  let a := UnitAddTorus.mFourierBasis.repr f
  have ha : Summable (fun n => ‖a n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
  have hs : ‖f‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, a, LinearIsometryEquiv.norm_map] using
      (lp.norm_rpow_eq_tsum (by norm_num) a)
  rw [hs, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ha]
  simp only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm, a, UnitAddTorus.mFourierBasis_repr, periodicModePower]

theorem tsum_sq_periodicDiscreteMultiscaleTransform (N : ℤ → ℕ) [∀ k, NeZero (N k)]
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hS : ∀ k, Set.InjOn (fun n : WaveVector => fun i => (n i : ZMod (N k))) (S k))
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k, periodicBandWeight (S k) (p k) n) = 1)
    (f : PeriodicMeanZeroL2) :
    (∑' z, ‖periodicDiscreteMultiscaleTransform N g S p f z‖ₑ ^ (2 : ℕ)) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.tsum_sigma']
  simp only [periodicDiscreteMultiscaleTransform, tsum_sq_periodicDiscreteBandTransform _ (hg _) _ (hS _) _ _]
  rw [ENNReal.tsum_comm, show ‖f‖ = ‖(f : PeriodicSignalL2)‖ from rfl, ofReal_norm_sq_periodicSignal_eq_modes]
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_mul_right]
  by_cases hn : n = 0
  · simp [hn, periodicModePower, (mem_periodicMeanZero f).mp f.prop]
  · rw [hp _ hn, one_mul]

private theorem memℓp_periodicDiscreteMultiscaleTransform (N : ℤ → ℕ) [∀ k, NeZero (N k)]
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hS : ∀ k, Set.InjOn (fun n : WaveVector => fun i => (n i : ZMod (N k))) (S k))
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k, periodicBandWeight (S k) (p k) n) = 1)
    (f : PeriodicMeanZeroL2) : Memℓp (periodicDiscreteMultiscaleTransform N g S p f) 2 := by
  let a := periodicDiscreteMultiscaleTransform N g S p f
  have ht : (∑' z, ((‖a z‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
    simp only [ENNReal.coe_pow]
    change (∑' z, ‖a z‖ₑ ^ (2 : ℕ)) ≠ ⊤
    rw [tsum_sq_periodicDiscreteMultiscaleTransform N g S p hS hg hp f]
    exact ENNReal.ofReal_ne_top
  rw [memℓp_gen_iff (by norm_num), ENNReal.toReal_ofNat]
  simpa only [NNReal.coe_pow, coe_nnnorm, Real.rpow_two] using
    (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ht)

/-- Sampling each shell on its own torus grid gives a tight discrete frame
    on physical mean-zero signals. -/
noncomputable def periodicDiscreteMultiscaleIsometry (N : ℤ → ℕ) [∀ k, NeZero (N k)]
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hS : ∀ k, Set.InjOn (fun n : WaveVector => fun i => (n i : ZMod (N k))) (S k))
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k, periodicBandWeight (S k) (p k) n) = 1) :
    PeriodicMeanZeroL2 →ₗᵢ[ℂ] lp (fun _ : PeriodicDiscretePhase N => ℂ) 2 where
  toFun f := ⟨periodicDiscreteMultiscaleTransform N g S p f,
    memℓp_periodicDiscreteMultiscaleTransform N g S p hS hg hp f⟩
  map_add' f h := by
    apply Subtype.ext
    funext z
    change periodicDiscreteBandTransform _ _ _ ((f : PeriodicSignalL2) + (h : PeriodicSignalL2)) z.2 = _
    simp only [lp.coeFn_add, Pi.add_apply, periodicDiscreteMultiscaleTransform,
      periodicDiscreteBandTransform_eq_inner, inner_add_right]
  map_smul' c f := by
    apply Subtype.ext
    funext z
    change periodicDiscreteBandTransform _ _ _ (c • (f : PeriodicSignalL2)) z.2 = _
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, periodicDiscreteMultiscaleTransform,
      periodicDiscreteBandTransform_eq_inner, inner_smul_right, smul_eq_mul]
  norm_map' f := by
    let F : lp (fun _ : PeriodicDiscretePhase N => ℂ) 2 := ⟨periodicDiscreteMultiscaleTransform N g S p f,
      memℓp_periodicDiscreteMultiscaleTransform N g S p hS hg hp f⟩
    change ‖F‖ = ‖f‖
    have ht : Summable (fun z => ‖F z‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp F)
    have hnorm : ‖F‖ ^ 2 = ∑' z, ‖F z‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) F)
    have hpow : ENNReal.ofReal (‖F‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [hnorm, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ht]
      simp only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]
      simpa only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm] using
        (tsum_sq_periodicDiscreteMultiscaleTransform N g S p hS hg hp f)
    have h := congrArg ENNReal.toReal hpow
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at h
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

/-- The sampled frame for the existing Gaussian windows and physical dyadic
    band multipliers. -/
noncomputable def periodicDyadicDiscreteGaussianIsometry :
    PeriodicMeanZeroL2 →ₗᵢ[ℂ] lp (fun _ : PeriodicDiscretePhase periodicDyadicGridSize => ℂ) 2 :=
  periodicDiscreteMultiscaleIsometry periodicDyadicGridSize
    (fun k => periodicGaussianWindow (periodicDyadicScale k)) periodicDyadicBandModes periodicDyadicBand
    periodicDyadicBand_injOn_periodicGrid
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn)

/-- The original banded Gaussian atom with the torus grid normalization. -/
noncomputable def periodicDyadicDiscreteGaussianAtom
    (z : PeriodicDiscretePhase periodicDyadicGridSize) : PeriodicMeanZeroL2 :=
  ⟨((Real.sqrt ((periodicDyadicGridSize z.1 : ℝ) ^ 3))⁻¹ : ℂ) •
      periodicBandedPacketAtom (periodicGaussianWindow (periodicDyadicScale z.1))
        (periodicDyadicBandModes z.1) (periodicDyadicBand z.1)
        (periodicPacketGridPoint z.2.1, z.2.2), by
    rw [mem_periodicMeanZero, ← periodicModeFunctional_apply, map_smul, periodicModeFunctional_apply,
      periodicBandedPacketAtom, mFourierCoeff_periodicFourierBand,
      if_neg (periodicDyadicBandModes_zero_notMem z.1), smul_zero]⟩

theorem periodicDyadicDiscreteGaussianIsometry_apply (f : PeriodicMeanZeroL2)
    (z : PeriodicDiscretePhase periodicDyadicGridSize) :
    periodicDyadicDiscreteGaussianIsometry f z = ⟪periodicDyadicDiscreteGaussianAtom z, f⟫_ℂ :=
  periodicDiscreteBandTransform_eq_inner _ _ _ f z.2

/-- The adjoint of the discrete analysis synthesizes the sampled packet at
    a single frame label. -/
theorem periodicDyadicDiscreteGaussianIsometry_adjoint_single
    (z : PeriodicDiscretePhase periodicDyadicGridSize) [DecidableEq (PeriodicDiscretePhase periodicDyadicGridSize)] :
    (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 _ _ _ _ _ _ periodicMeanZeroComplete _
      periodicDyadicDiscreteGaussianIsometry.toContinuousLinearMap) (lp.single 2 z (1 : ℂ)) =
      periodicDyadicDiscreteGaussianAtom z := by
  let A := periodicDyadicDiscreteGaussianIsometry
  let D := @ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 _ _ _ _ _ _ periodicMeanZeroComplete _
    A.toContinuousLinearMap
  let a := D (lp.single 2 z (1 : ℂ))
  let b := periodicDyadicDiscreteGaussianAtom z
  have h (f : PeriodicMeanZeroL2) : ⟪a, f⟫_ℂ = ⟪b, f⟫_ℂ := by
    dsimp only [a, D]
    rw [@ContinuousLinearMap.adjoint_inner_left ℂ PeriodicMeanZeroL2 _ _ _ _ _ _ periodicMeanZeroComplete _,
      lp.inner_single_left, RCLike.inner_apply', map_one, one_mul]
    exact periodicDyadicDiscreteGaussianIsometry_apply f z
  have hz : ⟪a - b, a - b⟫_ℂ = 0 := by rw [inner_sub_left, h, sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hz)

/-- The discrete Gaussian coefficients reconstruct each physical mean-zero
    signal as a strongly convergent packet expansion. -/
theorem hasSum_periodicDyadicDiscreteGaussianAtom (f : PeriodicMeanZeroL2) :
    HasSum (fun z => periodicDyadicDiscreteGaussianIsometry f z • periodicDyadicDiscreteGaussianAtom z) f := by
  classical
  let V := periodicDyadicDiscreteGaussianIsometry
  let D := @ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 _ _ _ _ _ _ periodicMeanZeroComplete _
    V.toContinuousLinearMap
  have hleft (h : PeriodicMeanZeroL2) : ⟪D (V f), h⟫_ℂ = ⟪f, h⟫_ℂ := by
    dsimp only [D]
    rw [@ContinuousLinearMap.adjoint_inner_left ℂ PeriodicMeanZeroL2 _ _ _ _ _ _ periodicMeanZeroComplete _]
    exact V.inner_map_map f h
  have hz : ⟪D (V f) - f, D (V f) - f⟫_ℂ = 0 := by rw [inner_sub_left, hleft, sub_self]
  have hD : D (V f) = f := sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hz)
  have hmap (z : PeriodicDiscretePhase periodicDyadicGridSize) :
      D (lp.single 2 z (V f z)) = V f z • periodicDyadicDiscreteGaussianAtom z := by
    have hsingle : lp.single (E := fun _ => ℂ) 2 z (V f z) = V f z • lp.single 2 z (1 : ℂ) := by
      apply Subtype.ext
      funext w
      by_cases h : w = z <;> simp [lp.single_apply, Pi.single_apply, h]
    rw [hsingle, map_smul]
    congr 1
    exact periodicDyadicDiscreteGaussianIsometry_adjoint_single z
  have hs := D.hasSum (lp.hasSum_single (by norm_num) (V f))
  simpa only [hmap, hD] using hs

end NavierStokes
