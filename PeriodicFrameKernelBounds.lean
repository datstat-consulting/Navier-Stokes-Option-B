import PeriodicPacketFrame
import AnnularKernel
import ShellConvection
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Schur estimates for the periodic multiscale frame

The kernel of synthesis followed by analysis acts between supported
scale slices. Its mixed row and column bounds control leakage from an input
core to an exterior set, including the overlaps of neighboring scales.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

abbrev PeriodicFramePhase := ℤ × (PacketTorus × WaveVector)

noncomputable def periodicMultiscaleKernel (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ) (z w : PeriodicFramePhase) : ℂ :=
  periodicPacketKernel (g z.1) (g w.1) (S z.1) (S w.1) (p z.1) (p w.1) z.2 w.2

private theorem measurable_cross_products {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] :
    Measurable (fun v : (A × B) × (C × D) => ((v.1.1, v.2.1), (v.1.2, v.2.2))) :=
  (measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd)

theorem measurable_periodicPacketKernel (g h : C(PacketTorus, ℂ)) (S T : Finset WaveVector)
    (p q : WaveVector → ℝ) : Measurable (Function.uncurry (periodicPacketKernel g h S T p q)) := by
  let X := (PacketTorus × WaveVector) × (PacketTorus × WaveVector)
  have hx : Measurable (fun zw : X => zw.1.1 - zw.2.1) := measurable_fst.fst.sub measurable_snd.fst
  have hξ : Measurable (fun zw : X => zw.1.2) := measurable_fst.snd
  have hη : Measurable (fun zw : X => zw.2.2) := measurable_snd.snd
  let b (n : WaveVector) (zw : X) := (p n : ℂ) * (q n : ℂ) * UnitAddTorus.mFourier n (zw.1.1 - zw.2.1) *
    ((starRingEnd ℂ) (UnitAddTorus.mFourierCoeff g (n - zw.1.2)) * UnitAddTorus.mFourierCoeff h (n - zw.2.2))
  have hsum : Function.uncurry (periodicPacketKernel g h S T p q) = fun zw : X => ∑ n ∈ S ∩ T, b n zw :=
    funext fun zw => periodicPacketKernel_eq_sum g h S T p q zw.1 zw.2
  rw [hsum]
  apply Finset.measurable_fun_sum
  intro n _
  have hg : Measurable (fun m : WaveVector => (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff g (n - m))) :=
    measurable_of_countable _
  have hh : Measurable (fun m : WaveVector => UnitAddTorus.mFourierCoeff h (n - m)) :=
    measurable_of_countable _
  exact (measurable_const.mul ((UnitAddTorus.mFourier n).continuous.measurable.comp hx)).mul
    ((hg.comp hξ).mul (hh.comp hη))

theorem measurable_periodicMultiscaleKernel (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ) :
    Measurable (Function.uncurry (periodicMultiscaleKernel g S p)) := by
  let F (a : (ℤ × ℤ) × ((PacketTorus × WaveVector) × (PacketTorus × WaveVector))) :=
    periodicPacketKernel (g a.1.1) (g a.1.2) (S a.1.1) (S a.1.2) (p a.1.1) (p a.1.2) a.2.1 a.2.2
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro kj
    change Measurable (Function.uncurry (periodicPacketKernel (g kj.1) (g kj.2)
      (S kj.1) (S kj.2) (p kj.1) (p kj.2)))
    exact measurable_periodicPacketKernel (g kj.1) (g kj.2) (S kj.1) (S kj.2) (p kj.1) (p kj.2)
  change Measurable (F ∘ fun zw : PeriodicFramePhase × PeriodicFramePhase =>
    ((zw.1.1, zw.2.1), (zw.1.2, zw.2.2)))
  exact hF.comp measurable_cross_products

private theorem hasFiniteSupport_frequency_shift {a : WaveVector → ℂ} (ha : a.HasFiniteSupport)
    (d : WaveVector) : (fun n => a (n + d)).HasFiniteSupport := by
  let e := Equiv.addRight d
  change (e ⁻¹' Function.support a).Finite
  exact ha.preimage e.injective.injOn

theorem hasFiniteSupport_iterate_fwdDiff {a : WaveVector → ℂ} (ha : a.HasFiniteSupport)
    (d : WaveVector) (N : ℕ) : ((fwdDiff d)^[N] a).HasFiniteSupport := by
  induction N with
  | zero => exact ha
  | succ N hN =>
    rw [Function.iterate_succ_apply']
    exact (hasFiniteSupport_frequency_shift hN d).sub hN

theorem summable_periodicCharacter_mul {a : WaveVector → ℂ} (ha : a.HasFiniteSupport)
    (x : PacketTorus) : Summable (fun n => UnitAddTorus.mFourier n x * a n) := by
  apply summable_of_hasFiniteSupport
  apply ha.subset
  intro n hn
  change UnitAddTorus.mFourier n x * a n ≠ 0 at hn
  change a n ≠ 0
  exact fun h => hn (by rw [h, mul_zero])

private theorem tsum_periodicCharacter_mul_forwardDiff {a : WaveVector → ℂ} (ha : a.HasFiniteSupport)
    (d : WaveVector) (x : PacketTorus) :
    (∑' n, UnitAddTorus.mFourier n x * (a (n + d) - a n)) =
      (UnitAddTorus.mFourier (-d) x - 1) * ∑' n, UnitAddTorus.mFourier n x * a n := by
  have hshift :
      (∑' n, UnitAddTorus.mFourier n x * a (n + d)) =
        UnitAddTorus.mFourier (-d) x * ∑' n, UnitAddTorus.mFourier n x * a n := by
    calc
      _ = ∑' n, UnitAddTorus.mFourier (-d) x * (UnitAddTorus.mFourier (n + d) x * a (n + d)) := by
        apply tsum_congr
        intro n
        rw [← mul_assoc, ← UnitAddTorus.mFourier_add, show -d + (n + d) = n by abel]
      _ = _ := by
        rw [tsum_mul_left]
        exact congrArg (fun v => UnitAddTorus.mFourier (-d) x * v)
          ((Equiv.addRight d).tsum_eq (fun n => UnitAddTorus.mFourier n x * a n))
  simp only [mul_sub]
  rw [(summable_periodicCharacter_mul (hasFiniteSupport_frequency_shift ha d) x).tsum_sub
    (summable_periodicCharacter_mul ha x), hshift]
  ring

/-- Periodic summation by parts against a character, iterated in one
    frequency direction. The translated difference has finite support. -/
theorem tsum_periodicCharacter_mul_iterate_forwardDiff {a : WaveVector → ℂ} (ha : a.HasFiniteSupport)
    (d : WaveVector) (x : PacketTorus) (N : ℕ) :
    let Δ (b : WaveVector → ℂ) (n : WaveVector) := b (n + d) - b n
    (∑' n, UnitAddTorus.mFourier n x * ((Δ^[N]) a) n) =
      (UnitAddTorus.mFourier (-d) x - 1) ^ N * ∑' n, UnitAddTorus.mFourier n x * a n := by
  intro Δ
  have hfin (N : ℕ) : ((Δ^[N]) a).HasFiniteSupport := by
    exact hasFiniteSupport_iterate_fwdDiff ha d N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    change (∑' n, UnitAddTorus.mFourier n x *
      (((Δ^[N]) a) (n + d) - ((Δ^[N]) a) n)) = _
    rw [tsum_periodicCharacter_mul_forwardDiff (hfin N) d x, ih, pow_succ']
    ring

/-- Fourier amplitude of the kernel, extended by zero off the common band. -/
noncomputable def periodicPacketFourierAmplitude (g h : C(PacketTorus, ℂ)) (S T : Finset WaveVector)
    (p q : WaveVector → ℝ) (v w : WaveVector) : WaveVector → ℂ :=
  (↑(S ∩ T) : Set WaveVector).indicator (fun n => (p n : ℂ) * (q n : ℂ) *
    ((starRingEnd ℂ) (UnitAddTorus.mFourierCoeff g (n - v)) * UnitAddTorus.mFourierCoeff h (n - w)))

private theorem periodicPacketFourierAmplitude_finiteSupport (g h : C(PacketTorus, ℂ)) (S T : Finset WaveVector)
    (p q : WaveVector → ℝ) (v w : WaveVector) :
    (periodicPacketFourierAmplitude g h S T p q v w).HasFiniteSupport := by
  apply (S ∩ T).finite_toSet.subset
  intro n hn
  by_contra hnot
  exact hn (indicator_of_notMem hnot _)

/-- Spatial oscillation of the measured interscale kernel can be moved
    entirely onto finite differences of the overlapping Fourier amplitude. -/
theorem periodicPacketKernel_mul_character_diff_pow_eq_tsum (g h : C(PacketTorus, ℂ)) (S T : Finset WaveVector)
    (p q : WaveVector → ℝ) (z w : PacketTorus × WaveVector) (d : WaveVector) (N : ℕ) :
    let a := periodicPacketFourierAmplitude g h S T p q z.2 w.2
    let Δ (b : WaveVector → ℂ) (n : WaveVector) := b (n + d) - b n
    (UnitAddTorus.mFourier (-d) (z.1 - w.1) - 1) ^ N * periodicPacketKernel g h S T p q z w =
      ∑' n, UnitAddTorus.mFourier n (z.1 - w.1) * ((Δ^[N]) a) n := by
  intro a Δ
  have ha : a.HasFiniteSupport := periodicPacketFourierAmplitude_finiteSupport g h S T p q z.2 w.2
  have hsum : (∑' n, UnitAddTorus.mFourier n (z.1 - w.1) * a n) = periodicPacketKernel g h S T p q z w := by
    rw [tsum_eq_sum (s := S ∩ T) (fun n hn => by
      have hz : a n = 0 := indicator_of_notMem hn _
      rw [hz, mul_zero]), periodicPacketKernel_eq_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have h := indicator_of_mem (show n ∈ (↑(S ∩ T) : Set WaveVector) from hn)
      (fun n => (p n : ℂ) * (q n : ℂ) * ((starRingEnd ℂ) (UnitAddTorus.mFourierCoeff g (n - z.2)) *
        UnitAddTorus.mFourierCoeff h (n - w.2)))
    change a n = _ at h
    rw [h]
    ring
  calc
    _ = (UnitAddTorus.mFourier (-d) (z.1 - w.1) - 1) ^ N *
        ∑' n, UnitAddTorus.mFourier n (z.1 - w.1) * a n := by rw [hsum]
    _ = _ := (tsum_periodicCharacter_mul_iterate_forwardDiff ha d (z.1 - w.1) N).symm

local instance : SFinite periodicMultiscaleMeasure := by
  unfold periodicMultiscaleMeasure
  infer_instance

private theorem enorm_periodicCharacter (n : WaveVector) (x : PacketTorus) :
    ‖UnitAddTorus.mFourier n x‖ₑ = 1 := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_torusPoint.surjective x
  have h : UnitAddTorus.mFourier n (torusPoint y) = modeCharacter n y := (modeCharacter_eq_mFourier n y).symm
  rw [h, ← ofReal_norm, norm_modeCharacter, ENNReal.ofReal_one]

theorem norm_periodicCharacter (n : WaveVector) (x : PacketTorus) :
    ‖UnitAddTorus.mFourier n x‖ = 1 := by
  simpa only [toReal_enorm, ENNReal.toReal_one] using
    congrArg ENNReal.toReal (enorm_periodicCharacter n x)

theorem norm_tsum_periodicCharacter_mul_le {a : WaveVector → ℂ} (ha : a.HasFiniteSupport)
    (x : PacketTorus) :
    ‖∑' n, UnitAddTorus.mFourier n x * a n‖ ≤ ∑' n, ‖a n‖ := by
  refine (norm_tsum_le_tsum_norm (summable_periodicCharacter_mul ha x).norm).trans_eq ?_
  exact tsum_congr fun n => by rw [norm_mul, norm_periodicCharacter, one_mul]

private theorem norm_unitAddCircle_mul_four_le_fourier_sub_one (u : UnitAddCircle) :
    4 * ‖u‖ ≤ ‖fourier 1 u - 1‖ := by
  have hu : u ∈ (QuotientAddGroup.mk : ℝ → UnitAddCircle) '' Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
    rw [AddCircle.coe_image_Ioc_eq 1 (-(1 / 2) : ℝ)]
    exact mem_univ _
  obtain ⟨x, hx, rfl⟩ := hu
  change 4 * ‖(↑x : UnitAddCircle)‖ ≤ ‖fourier 1 (↑x : UnitAddCircle) - 1‖
  have hhalf : |x| ≤ 1 / 2 := abs_le.mpr ⟨hx.1.le, by linarith [hx.2]⟩
  have hnorm : ‖(↑x : UnitAddCircle)‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa only [abs_one] using hhalf)
  have hf : fourier 1 (↑x : UnitAddCircle) = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    rw [fourier_coe_apply]
    push_cast
    ring
  have hs : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin hs
  rw [abs_mul, abs_of_pos Real.pi_pos, show 2 / Real.pi * (Real.pi * |x|) = 2 * |x| by
    field_simp [Real.pi_pos.ne']] at hsin
  rw [hnorm, hf, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hsin]

/-- The factor produced by summation by parts controls the displacement in
    the corresponding torus coordinate, including at the period boundary. -/
theorem norm_periodicCoordinate_mul_four_le_character_sub_one (x : PacketTorus) (i : Fin 3) :
    4 * ‖x i‖ ≤ ‖UnitAddTorus.mFourier (-(Pi.single i (1 : ℤ))) x - 1‖ := by
  have he : UnitAddTorus.mFourier (-(Pi.single i (1 : ℤ))) x - 1 =
      (starRingEnd ℂ) (UnitAddTorus.mFourier (Pi.single i (1 : ℤ)) x - 1) := by
    rw [map_sub, map_one, UnitAddTorus.mFourier_neg]
  rw [he, Complex.norm_conj, UnitAddTorus.mFourier_single]
  exact norm_unitAddCircle_mul_four_le_fourier_sub_one (x i)

/-- Summation by parts turns the absolute sum of the Fourier amplitude
    differences into spatial decay of the interscale kernel. -/
theorem norm_periodicPacketKernel_mul_coordinate_pow_le (g h : C(PacketTorus, ℂ)) (S T : Finset WaveVector)
    (p q : WaveVector → ℝ) (z w : PacketTorus × WaveVector) (i : Fin 3) (N : ℕ) :
    (4 * ‖(z.1 - w.1) i‖) ^ N * ‖periodicPacketKernel g h S T p q z w‖ ≤
      ∑' n, ‖((fwdDiff (Pi.single i (1 : ℤ)))^[N] (periodicPacketFourierAmplitude g h S T p q z.2 w.2)) n‖ := by
  let d : WaveVector := Pi.single i 1
  let f := ((fwdDiff d)^[N] (periodicPacketFourierAmplitude g h S T p q z.2 w.2))
  let x := z.1 - w.1
  have hx := norm_periodicCoordinate_mul_four_le_character_sub_one x i
  calc
    _ ≤ ‖UnitAddTorus.mFourier (-d) x - 1‖ ^ N * ‖periodicPacketKernel g h S T p q z w‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx _) (norm_nonneg _)
    _ = ‖∑' n, UnitAddTorus.mFourier n x * f n‖ := by
      rw [← norm_pow, ← norm_mul]
      exact congrArg norm (periodicPacketKernel_mul_character_diff_pow_eq_tsum g h S T p q z w d N)
    _ ≤ _ := norm_tsum_periodicCharacter_mul_le
      (hasFiniteSupport_iterate_fwdDiff (periodicPacketFourierAmplitude_finiteSupport g h S T p q z.2 w.2) d N) x

theorem le_two_pow_mul_div_one_add_pow_of_le (N : ℕ) {K x C : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hbase : K ≤ C) (hscaled : x ^ N * K ≤ C) :
    K ≤ (2 : ℝ) ^ N * C / (1 + x) ^ N := by
  rw [le_div_iff₀ (pow_pos (by positivity : 0 < 1 + x) _)]
  by_cases hh : 1 ≤ x
  · calc
      _ ≤ K * (2 * x) ^ N := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hh]) _
      _ = (2 : ℝ) ^ N * (x ^ N * K) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (by positivity)
  · calc
      _ ≤ K * (2 : ℝ) ^ N := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact pow_le_pow_left₀ (by positivity) (by linarith only [lt_of_not_ge hh]) _
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ (2 : ℝ) ^ N)

/-- Combine a zeroth-order kernel bound with a bound on the sum of amplitude
    differences to get decay in one periodic spatial coordinate. -/
theorem norm_periodicPacketKernel_le_of_axis_difference_bound (g h : C(PacketTorus, ℂ))
    (S T : Finset WaveVector) (p q : WaveVector → ℝ) (z w : PacketTorus × WaveVector) (i : Fin 3) (N : ℕ)
    {R C : ℝ} (hR : 0 < R) (hK : ‖periodicPacketKernel g h S T p q z w‖ ≤ C)
    (hdiff : (∑' n, ‖((fwdDiff (Pi.single i (1 : ℤ)))^[N]
      (periodicPacketFourierAmplitude g h S T p q z.2 w.2)) n‖) ≤ C / R ^ N) :
    ‖periodicPacketKernel g h S T p q z w‖ ≤
      (2 : ℝ) ^ N * C / (1 + R * ‖(z.1 - w.1) i‖) ^ N := by
  let r := ‖(z.1 - w.1) i‖
  let K := ‖periodicPacketKernel g h S T p q z w‖
  have hr : 0 ≤ r := norm_nonneg _
  have hKn : 0 ≤ K := norm_nonneg _
  have hd : r ^ N * K ≤ C / R ^ N := calc
    _ ≤ (4 * r) ^ N * K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (by linarith only [hr]) _) hKn
    _ ≤ _ := (norm_periodicPacketKernel_mul_coordinate_pow_le g h S T p q z w i N).trans hdiff
  have hscaled : (R * r) ^ N * K ≤ C := by
    have hh := (le_div_iff₀ (pow_pos hR _)).mp hd
    simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hh
  exact le_two_pow_mul_div_one_add_pow_of_le N hKn (mul_nonneg hR.le hr) hK hscaled

/-- Decay in the separation of two modulation frequencies follows from the
    two Fourier window profiles. The band cardinality is counted once. -/
theorem norm_periodicPacketKernel_le_of_window_decay (g h : C(PacketTorus, ℂ)) (S T : Finset WaveVector)
    (p q : WaveVector → ℝ) (z w : PacketTorus × WaveVector) (N : ℕ)
    {R Cg Ch M : ℝ} (hR : 0 < R) (hCg : 0 ≤ Cg) (hCh : 0 ≤ Ch)
    (hp : ∀ n ∈ S, |p n| ≤ 1) (hq : ∀ n ∈ T, |q n| ≤ 1)
    (hg : ∀ n, ‖UnitAddTorus.mFourierCoeff g n‖ ≤ Cg / (1 + frequencyMagnitude n / R) ^ N)
    (hh : ∀ n, ‖UnitAddTorus.mFourierCoeff h n‖ ≤ Ch / (1 + frequencyMagnitude n / R) ^ N)
    (hcard : ((S ∩ T).card : ℝ) * (Cg * Ch) ≤ M) :
    ‖periodicPacketKernel g h S T p q z w‖ ≤ M / (1 + frequencyMagnitude (z.2 - w.2) / R) ^ N := by
  let D (n : WaveVector) := 1 + frequencyMagnitude n / R
  have hD (n : WaveVector) : 0 < D n :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (div_nonneg (frequencyMagnitude_nonneg n) hR.le))
  have hsep (n : WaveVector) : D (z.2 - w.2) ≤ D (n - z.2) * D (n - w.2) := by
    have ht := frequencyMagnitude_sub_le (n - w.2) (n - z.2)
    rw [show n - w.2 - (n - z.2) = z.2 - w.2 by abel] at ht
    have hdiv := div_le_div_of_nonneg_right ht hR.le
    rw [add_div] at hdiv
    dsimp only [D]
    nlinarith only [hdiv, mul_nonneg (div_nonneg (frequencyMagnitude_nonneg (n - z.2)) hR.le)
      (div_nonneg (frequencyMagnitude_nonneg (n - w.2)) hR.le)]
  let b (n : WaveVector) := (p n : ℂ) * (q n : ℂ) * UnitAddTorus.mFourier n (z.1 - w.1) *
    ((starRingEnd ℂ) (UnitAddTorus.mFourierCoeff g (n - z.2)) * UnitAddTorus.mFourierCoeff h (n - w.2))
  have hb (n : WaveVector) (hn : n ∈ S ∩ T) : ‖b n‖ ≤ (Cg * Ch) / D (z.2 - w.2) ^ N := by
    have hn' := Finset.mem_inter.mp hn
    have hphase : ‖UnitAddTorus.mFourier n (z.1 - w.1)‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal (enorm_periodicCharacter n (z.1 - w.1))
    have hpq : |p n| * |q n| ≤ 1 :=
      (mul_le_mul (hp n hn'.1) (hq n hn'.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    calc
      _ = (|p n| * |q n|) * (‖UnitAddTorus.mFourierCoeff g (n - z.2)‖ *
          ‖UnitAddTorus.mFourierCoeff h (n - w.2)‖) := by
        simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase, mul_one, Complex.norm_conj]
      _ ≤ ‖UnitAddTorus.mFourierCoeff g (n - z.2)‖ * ‖UnitAddTorus.mFourierCoeff h (n - w.2)‖ :=
        mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hpq
      _ ≤ (Cg / D (n - z.2) ^ N) * (Ch / D (n - w.2) ^ N) :=
        mul_le_mul (hg _) (hh _) (norm_nonneg _) (div_nonneg hCg (pow_nonneg (hD _).le _))
      _ = (Cg * Ch) / (D (n - z.2) * D (n - w.2)) ^ N := by rw [mul_pow, div_mul_div_comm]
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hCg hCh) (pow_pos (hD _) _)
        (pow_le_pow_left₀ (hD _).le (hsep n) _)
  calc
    _ = ‖∑ n ∈ S ∩ T, b n‖ := congrArg norm (periodicPacketKernel_eq_sum g h S T p q z w)
    _ ≤ ∑ n ∈ S ∩ T, ‖b n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S ∩ T, (Cg * Ch) / D (z.2 - w.2) ^ N := Finset.sum_le_sum hb
    _ = (((S ∩ T).card : ℝ) * (Cg * Ch)) / D (z.2 - w.2) ^ N := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right hcard (pow_nonneg (hD _).le _)

/-- Schur leakage bound for analysis of the synthesis of coefficients on
    `core`, measured on `exterior`. Both kernel integrals run over the whole
    indicated set, so the estimate has no factor for the number of tubes. -/
theorem lintegral_periodicMultiscaleAdjoint_restrict_le (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (hzero : ∀ k, 0 ∉ S k) {core exterior : Set PeriodicFramePhase} (hcore : MeasurableSet core)
    (F : PeriodicMultiscaleL2) {A B : ℝ≥0∞}
    (hrow : ∀ᵐ z ∂periodicMultiscaleMeasure.restrict exterior,
      (∫⁻ w in core, ‖periodicMultiscaleKernel g S p z w‖ₑ ∂periodicMultiscaleMeasure) ≤ A)
    (hcol : ∀ᵐ w ∂periodicMultiscaleMeasure.restrict core,
      (∫⁻ z in exterior, ‖periodicMultiscaleKernel g S p z w‖ₑ ∂periodicMultiscaleMeasure) ≤ B) :
    let a := core.indicator (fun _ => (1 : ℝ))
    let ha : Measurable a := measurable_const.indicator hcore
    let hb : ∀ w, |a w| ≤ 1 := fun w => by by_cases hw : w ∈ core <;> simp [a, hw]
    let V := periodicMultiscaleIsometry g S p hg hp
    let f := (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
      periodicMeanZeroComplete _ V.toContinuousLinearMap) (realL2Multiplier a ha hb F)
    (∫⁻ z in exterior, ‖periodicMultiscaleTransform g S p f z‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure) ≤
      (A * B) * ∫⁻ w in core, ‖F w‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure := by
  intro a ha hb V f
  let M := realL2Multiplier a ha hb F
  let G (z w : PeriodicFramePhase) :=
    periodicMultiscaleKernel g S p z w * (UnitAddTorus.mFourier w.2.2 w.2.1 * F w)
  have hrepr (z : PeriodicFramePhase) :
      centeredPeriodicPacketTransform (g z.1) (periodicFourierBand (S z.1) (p z.1) f) z.2 =
        ∫ w in core, G z w ∂periodicMultiscaleMeasure := by
    calc
      _ = ∫ w, periodicMultiscaleKernel g S p z w * (UnitAddTorus.mFourier w.2.2 w.2.1 * M w)
          ∂periodicMultiscaleMeasure :=
        centeredPeriodicPacketTransform_multiscaleAdjoint_eq_integral g S p hg hp z.1 z.2 (hzero z.1) M
      _ = _ := by
        rw [← integral_indicator hcore]
        apply integral_congr_ae
        filter_upwards [coeFn_realL2Multiplier ha hb F] with w hw
        rw [show M w = _ from hw]
        by_cases hc : w ∈ core <;> simp [G, a, hc]
  have hn (z : PeriodicFramePhase) : ‖periodicMultiscaleTransform g S p f z‖ₑ =
      ‖∫ w in core, G z w ∂periodicMultiscaleMeasure‖ₑ := by
    change ‖periodicPacketTransform (g z.1) (periodicFourierBand (S z.1) (p z.1) f) z.2‖ₑ = _
    rw [← ofReal_norm, ← ofReal_norm, ← norm_centeredPeriodicPacketTransform, hrepr]
  simp only [hn]
  apply lintegral_norm_kernel_operator_le (K := fun zw => ‖periodicMultiscaleKernel g S p zw.1 zw.2‖ₑ)
    (continuous_enorm.measurable.comp (measurable_periodicMultiscaleKernel g S p))
    (Lp.stronglyMeasurable F).measurable hrow hcol
  intro z w
  dsimp only [G]
  rw [enorm_mul, enorm_mul, enorm_periodicCharacter, one_mul]

end NavierStokes
