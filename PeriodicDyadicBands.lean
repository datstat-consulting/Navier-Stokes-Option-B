import PeriodicGaussianWindow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Smooth dyadic bands for the periodic Gaussian frame

The squared profile telescopes across scales. Its support occupies two
neighboring dyadic annuli, with a smooth transition at their endpoints.
-/

open Filter Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

private noncomputable def dyadicBandAngle (x : ℝ) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition ((x - 1) / 3)

private theorem dyadicBandAngle_eq_zero {x : ℝ} (hx : x ≤ 1) : dyadicBandAngle x = 0 := by
  rw [dyadicBandAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem dyadicBandAngle_eq_pi_div_two {x : ℝ} (hx : 4 ≤ x) : dyadicBandAngle x = Real.pi / 2 := by
  rw [dyadicBandAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- A smooth annular profile in the squared rescaled frequency. -/
noncomputable def dyadicAnnularProfile (x : ℝ) : ℝ :=
  Real.sin (dyadicBandAngle x) * Real.cos (dyadicBandAngle (x / 4))

theorem contDiff_dyadicAnnularProfile : ContDiff ℝ ∞ dyadicAnnularProfile := by
  have hangle : ContDiff ℝ ∞ dyadicBandAngle :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  exact (Real.contDiff_sin.comp hangle).mul (Real.contDiff_cos.comp (hangle.comp (contDiff_id.div_const _)))

private theorem dyadicAnnularProfile_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : dyadicAnnularProfile x = 0 := by
  rw [dyadicAnnularProfile, dyadicBandAngle_eq_zero hx, Real.sin_zero, zero_mul]

theorem dyadicAnnularProfile_eq_zero_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : dyadicAnnularProfile x = 0 := by
  rw [dyadicAnnularProfile, dyadicBandAngle_eq_pi_div_two (by linarith : 4 ≤ x / 4), Real.cos_pi_div_two, mul_zero]

private theorem dyadicAnnularProfile_sq (x : ℝ) :
    dyadicAnnularProfile x ^ 2 = Real.sin (dyadicBandAngle x) ^ 2 - Real.sin (dyadicBandAngle (x / 4)) ^ 2 := by
  rw [dyadicAnnularProfile, mul_pow]
  by_cases hx : x ≤ 4
  · rw [dyadicBandAngle_eq_zero (by linarith : x / 4 ≤ 1), Real.cos_zero, Real.sin_zero]
    norm_num
  · rw [dyadicBandAngle_eq_pi_div_two (le_of_not_ge hx), Real.sin_pi_div_two, one_pow, one_mul]
    linarith only [Real.sin_sq_add_cos_sq (dyadicBandAngle (x / 4))]

private theorem abs_dyadicAnnularProfile_le_one (x : ℝ) : |dyadicAnnularProfile x| ≤ 1 := by
  rw [dyadicAnnularProfile, abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

noncomputable def periodicDyadicScale (k : ℤ) : ℝ := (2 : ℝ) ^ k

theorem periodicDyadicScale_pos (k : ℤ) : 0 < periodicDyadicScale k := zpow_pos (by norm_num) _

theorem periodicDyadicScale_mono : Monotone periodicDyadicScale := fun _ _ h =>
  zpow_le_zpow_right₀ (by norm_num) h

private theorem periodicDyadicScale_add_one (k : ℤ) : periodicDyadicScale (k + 1) = 2 * periodicDyadicScale k := by
  simp [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]

private theorem periodicDyadicScale_sub_one (k : ℤ) : periodicDyadicScale (k - 1) = periodicDyadicScale k / 2 := by
  simp [periodicDyadicScale, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem periodicDyadicScale_sub_two (k : ℤ) : periodicDyadicScale (k - 2) = periodicDyadicScale k / 4 := by
  rw [periodicDyadicScale, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [periodicDyadicScale]

noncomputable def periodicDyadicBand (k : ℤ) (n : WaveVector) : ℝ :=
  dyadicAnnularProfile ((frequencyMagnitude n / periodicDyadicScale k) ^ 2)

theorem abs_periodicDyadicBand_le_one (k : ℤ) (n : WaveVector) : |periodicDyadicBand k n| ≤ 1 :=
  abs_dyadicAnnularProfile_le_one _

private theorem periodicDyadicBand_eq_zero_of_small {k : ℤ} {n : WaveVector}
    (h : frequencyMagnitude n ≤ periodicDyadicScale k) : periodicDyadicBand k n = 0 := by
  apply dyadicAnnularProfile_eq_zero_of_le_one
  have hr := periodicDyadicScale_pos k
  have hdivide : frequencyMagnitude n / periodicDyadicScale k ≤ 1 := (div_le_one hr).mpr h
  simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg (frequencyMagnitude_nonneg n) hr.le) hdivide 2

private theorem periodicDyadicBand_eq_zero_of_large {k : ℤ} {n : WaveVector}
    (h : 4 * periodicDyadicScale k ≤ frequencyMagnitude n) : periodicDyadicBand k n = 0 := by
  apply dyadicAnnularProfile_eq_zero_of_sixteen_le
  have hdivide : 4 ≤ frequencyMagnitude n / periodicDyadicScale k :=
    (le_div_iff₀ (periodicDyadicScale_pos k)).mpr h
  calc
    (16 : ℝ) = 4 ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num : 0 ≤ (4 : ℝ)) hdivide 2

/-- The finite lattice section for a single dyadic band. Frequencies at the
    transition endpoints have zero multiplier. -/
noncomputable def periodicDyadicBandModes (k : ℤ) : Finset WaveVector :=
  (waveBox ⌈4 * periodicDyadicScale k / (2 * Real.pi)⌉₊).filter fun n =>
    periodicDyadicScale k < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * periodicDyadicScale k

theorem mem_periodicDyadicBandModes {k : ℤ} {n : WaveVector} :
    n ∈ periodicDyadicBandModes k ↔
      periodicDyadicScale k < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * periodicDyadicScale k := by
  rw [periodicDyadicBandModes, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply mem_waveBox.mpr
  intro i
  refine (wave_coordinate_le n i).trans ((?_: Real.sqrt (waveLengthSq n) ≤ 4 * periodicDyadicScale k / (2 * Real.pi)).trans
    (Nat.le_ceil _))
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  simpa only [frequencyMagnitude, mul_comm] using h.2.le

theorem periodicDyadicBandModes_zero_notMem (k : ℤ) : (0 : WaveVector) ∉ periodicDyadicBandModes k := by
  intro hz
  have h := (mem_periodicDyadicBandModes.mp hz).1
  simp [frequencyMagnitude] at h
  exact (periodicDyadicScale_pos k).not_gt h

theorem periodicDyadicBand_eq_zero_of_notMem {k : ℤ} {n : WaveVector} (hn : n ∉ periodicDyadicBandModes k) :
    periodicDyadicBand k n = 0 := by
  by_cases hsmall : frequencyMagnitude n ≤ periodicDyadicScale k
  · exact periodicDyadicBand_eq_zero_of_small hsmall
  · exact periodicDyadicBand_eq_zero_of_large (le_of_not_gt fun h => hn (mem_periodicDyadicBandModes.mpr ⟨lt_of_not_ge hsmall, h⟩))

theorem periodicBandWeight_periodicDyadicBand_eq (k : ℤ) (n : WaveVector) :
    periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n =
      ENNReal.ofReal (periodicDyadicBand k n ^ 2) := by
  by_cases hn : n ∈ periodicDyadicBandModes k
  · simp only [periodicBandWeight, if_pos hn]
  · simp [periodicBandWeight, hn, periodicDyadicBand_eq_zero_of_notMem hn]

private theorem periodicDyadicBand_sq_pair {n : WaveVector} {k : ℤ}
    (hlo : periodicDyadicScale k ≤ frequencyMagnitude n)
    (hhi : frequencyMagnitude n < periodicDyadicScale (k + 1)) :
    periodicDyadicBand k n ^ 2 + periodicDyadicBand (k - 1) n ^ 2 = 1 := by
  let x := (frequencyMagnitude n / periodicDyadicScale k) ^ 2
  have hscale := periodicDyadicScale_pos k
  have hl : 1 ≤ frequencyMagnitude n / periodicDyadicScale k := (one_le_div hscale).mpr hlo
  have hh : frequencyMagnitude n / periodicDyadicScale k ≤ 2 := by
    apply (div_le_iff₀ hscale).mpr
    simpa only [periodicDyadicScale_add_one] using hhi.le
  have hx : 1 ≤ x := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hl 2
  have hx' : x ≤ 4 := calc
    _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg (frequencyMagnitude_nonneg n) hscale.le) hh 2
    _ = _ := by norm_num
  have hprev : (frequencyMagnitude n / periodicDyadicScale (k - 1)) ^ 2 = 4 * x := by
    rw [periodicDyadicScale_sub_one]
    dsimp only [x]
    field_simp [hscale.ne']
    ring
  rw [periodicDyadicBand, periodicDyadicBand, hprev]
  change dyadicAnnularProfile x ^ 2 + dyadicAnnularProfile (4 * x) ^ 2 = 1
  rw [dyadicAnnularProfile_sq, dyadicAnnularProfile_sq, show 4 * x / 4 = x by ring,
    dyadicBandAngle_eq_zero (by linarith : x / 4 ≤ 1), dyadicBandAngle_eq_pi_div_two (by linarith : 4 ≤ 4 * x),
    Real.sin_zero, Real.sin_pi_div_two]
  ring

/-- The tight-frame partition for the actual smooth dyadic multipliers. -/
theorem tsum_periodicDyadicBandWeight_eq_one {n : WaveVector} (hn : n ≠ 0) :
    (∑' k : ℤ, periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n) = 1 := by
  classical
  have hf : 0 < frequencyMagnitude n := mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos hn))
  obtain ⟨k, hk⟩ := exists_mem_Ico_zpow hf (by norm_num : (1 : ℝ) < 2)
  have hnot (j : ℤ) (hj : j ∉ ({k, k - 1} : Finset ℤ)) : periodicDyadicBand j n = 0 := by
    have hne : j ≠ k ∧ j ≠ k - 1 := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hj
    by_cases hjk : j < k
    · apply periodicDyadicBand_eq_zero_of_large
      have hscale := periodicDyadicScale_mono (show j ≤ k - 2 by omega)
      calc
        _ ≤ 4 * periodicDyadicScale (k - 2) := mul_le_mul_of_nonneg_left hscale (by norm_num)
        _ = periodicDyadicScale k := by rw [periodicDyadicScale_sub_two]; ring
        _ ≤ _ := hk.1
    · apply periodicDyadicBand_eq_zero_of_small
      exact hk.2.le.trans (periodicDyadicScale_mono (show k + 1 ≤ j by omega))
  rw [tsum_eq_sum (s := {k, k - 1}) (fun j hj => by simp [periodicBandWeight_periodicDyadicBand_eq, hnot j hj]),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  simp only [periodicBandWeight_periodicDyadicBand_eq]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), periodicDyadicBand_sq_pair hk.1 hk.2, ENNReal.ofReal_one]

/-- The periodic Gaussian analysis with its explicit normalized windows and
    its explicit smooth square partition. -/
noncomputable def periodicDyadicGaussianIsometry : PeriodicMeanZeroL2 →ₗᵢ[ℂ] PeriodicMultiscaleL2 :=
  periodicMultiscaleIsometry (fun k => periodicGaussianWindow (periodicDyadicScale k))
    periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn)

theorem periodicDyadicBandModes_disjoint_of_gap {k l : ℤ} (hkl : k + 2 ≤ l) :
    Disjoint (periodicDyadicBandModes k) (periodicDyadicBandModes l) := by
  apply Finset.disjoint_left.mpr
  intro n hk hl
  have he : periodicDyadicScale (k + 2) = 4 * periodicDyadicScale k := by
    have h := periodicDyadicScale_sub_two (k + 2)
    rw [show k + 2 - 2 = k by omega] at h
    linarith only [h]
  have hs := periodicDyadicScale_mono hkl
  rw [he] at hs
  exact (not_lt_of_ge hs) ((mem_periodicDyadicBandModes.mp hl).1.trans (mem_periodicDyadicBandModes.mp hk).2)

theorem card_periodicDyadicBandModes_le {k : ℤ} (hR : 1 ≤ periodicDyadicScale k) :
    ((periodicDyadicBandModes k).card : ℝ) ≤ (8 / (2 * Real.pi) + 3) ^ 3 * periodicDyadicScale k ^ 3 := by
  have hRp := periodicDyadicScale_pos k
  let R := periodicDyadicScale k
  let B := 4 * R / (2 * Real.pi)
  have hceil : (⌈B⌉₊ : ℝ) < B + 1 := Nat.ceil_lt_add_one (by dsimp only [B]; positivity)
  have hc : (periodicDyadicBandModes k).card ≤ (waveBox ⌈B⌉₊).card := Finset.card_filter_le _ _
  calc
    _ ≤ ((waveBox ⌈B⌉₊).card : ℝ) := by exact_mod_cast hc
    _ = (2 * (⌈B⌉₊ : ℝ) + 1) ^ 3 := by simp only [waveBox_card_eq, Nat.cast_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    _ ≤ ((8 / (2 * Real.pi) + 3) * R) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ 2 * B + 3 := by linarith only [hceil]
        _ = (8 / (2 * Real.pi)) * R + 3 := by dsimp only [B]; ring
        _ ≤ (8 / (2 * Real.pi)) * R + 3 * R := by
          have hR' : 1 ≤ R := hR
          linarith only [hR']
        _ = _ := by ring
    _ = _ := by rw [mul_pow]

private noncomputable def periodicDyadicSpatialProfile (x : Space) : ℝ :=
  dyadicAnnularProfile (∑ i : Fin 3, ((2 * Real.pi) * x i) ^ 2)

private theorem contDiff_periodicDyadicSpatialProfile : ContDiff ℝ ∞ periodicDyadicSpatialProfile := by
  apply contDiff_dyadicAnnularProfile.comp
  exact ContDiff.sum fun i _ => (contDiff_const.mul (contDiff_apply ℝ ℝ i)).pow 2

private noncomputable def periodicDyadicSpatialBox : Set Space :=
  Icc (fun _ => -(4 / (2 * Real.pi))) (fun _ => 4 / (2 * Real.pi))

private theorem periodicDyadicSpatialProfile_eq_zero_of_notMem {x : Space} (hx : x ∉ periodicDyadicSpatialBox) :
    periodicDyadicSpatialProfile x = 0 := by
  apply dyadicAnnularProfile_eq_zero_of_sixteen_le
  have hrad : ∃ i : Fin 3, 4 / (2 * Real.pi) < |x i| := by
    by_contra! hh
    exact hx ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩
  obtain ⟨i, hi⟩ := hrad
  have hi' : 4 ≤ (2 * Real.pi) * |x i| := by
    have ht := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hi.le
    simpa only [mul_comm] using ht
  calc
    (16 : ℝ) = 4 ^ 2 := by norm_num
    _ ≤ ((2 * Real.pi) * |x i|) ^ 2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (4 : ℝ)) hi' 2
    _ = ((2 * Real.pi) * x i) ^ 2 := by simp only [mul_pow, sq_abs]
    _ ≤ _ := Finset.single_le_sum (fun j _ => sq_nonneg ((2 * Real.pi) * x j)) (Finset.mem_univ i)

private noncomputable def axisDerivative (f : Space → ℝ) (i : Fin 3) : ℕ → Space → ℝ
  | 0 => f
  | m + 1 => fun x => fderiv ℝ (axisDerivative f i m) x (basis i)

private theorem contDiff_axisDerivative {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (m : ℕ) :
    ContDiff ℝ ∞ (axisDerivative f i m) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem axisDerivative_eq_zero_of_notMem {f : Space → ℝ} {B : Set Space} (hB : IsClosed B)
    (hf : ∀ x ∉ B, f x = 0) (i : Fin 3) (m : ℕ) {x : Space} (hx : x ∉ B) : axisDerivative f i m x = 0 := by
  induction m generalizing x with
  | zero => exact hf x hx
  | succ m ih =>
    have hopen : ∀ᶠ y in 𝓝 x, y ∈ Bᶜ := hB.isOpen_compl.mem_nhds hx
    have hnear : axisDerivative f i m =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      hopen.mono (fun _ hy => ih hy)
    have hf : HasFDerivAt (fun _ : Space => (0 : ℝ)) (0 : Space →L[ℝ] ℝ) x := hasFDerivAt_const 0 x
    change fderiv ℝ (axisDerivative f i m) x (basis i) = 0
    rw [hnear.fderiv_eq, hf.fderiv, ContinuousLinearMap.zero_apply]

private theorem exists_axisDerivative_bound {f : Space → ℝ} {B : Set Space} (hB : IsCompact B)
    (hf : ContDiff ℝ ∞ f) (hzero : ∀ x ∉ B, f x = 0) (i : Fin 3) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x, ‖axisDerivative f i m x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (contDiff_axisDerivative hf i m).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ B
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [axisDerivative_eq_zero_of_notMem hB.isClosed hzero i m hx, norm_zero]
    exact le_max_right _ _

/-- Sampling a smooth compactly supported profile at a positive scale bounds its
    lattice differences by the corresponding inverse powers of the scale. -/
theorem norm_waveRescaled_iterate_axis_fwdDiff_le {f : Space → ℝ} {B : Set Space}
    (hB : IsCompact B) (hf : ContDiff ℝ ∞ f) (hzero : ∀ x ∉ B, f x = 0) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) {R : ℝ}, 0 < R → ∀ (n : WaveVector),
      ‖((fwdDiff (Pi.single i (1 : ℤ)))^[m]
        (fun n : WaveVector => f (fun j => (n j : ℝ) / R))) n‖ ≤ C / R ^ m := by
  have hexists (i : Fin 3) := exists_axisDerivative_bound hB hf hzero i m
  choose B hB hbound using hexists
  let C := ∑ i : Fin 3, B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  refine ⟨C, hC, ?_⟩
  intro i R hR n
  let h := R⁻¹
  let e : WaveVector := Pi.single i 1
  let u (a : WaveVector) : Space := fun j => (a j : ℝ) / R
  let curve (a : WaveVector) (t : ℝ) := u a + t • basis i
  let F (j : ℕ) (t : ℝ) := axisDerivative f i j (curve n t)
  have hh : 0 ≤ h := inv_nonneg.mpr hR.le
  have hu (a : WaveVector) : u (a + e) = u a + h • basis i := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [u, e, h, basis, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one,
        smul_eq_mul, mul_one, add_div, one_div]
    · simp [u, e, basis, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hji]
  have hchange (a : WaveVector) : curve (a + e) = fun t => curve a (t + h) := by
    funext t
    change u (a + e) + t • basis i = u a + (t + h) • basis i
    rw [hu, add_smul]
    abel
  have hpull (l : ℕ) (a : WaveVector) : ((fwdDiff e)^[l] (f ∘ u)) a =
      ((fwdDiff h)^[l] (f ∘ curve a)) 0 := by
    induction l generalizing a with
    | zero => simp [curve]
    | succ l hl =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change ((fwdDiff e)^[l] (f ∘ u)) (a + e) - ((fwdDiff e)^[l] (f ∘ u)) a =
        ((fwdDiff h)^[l] (f ∘ curve a)) (0 + h) - ((fwdDiff h)^[l] (f ∘ curve a)) 0
      rw [hl, hl, hchange]
      congr 1
      exact fwdDiff_iter_comp_add h (f ∘ curve a) h l 0
  have hF (j : ℕ) (t : ℝ) : HasDerivAt (F j) (F (j + 1) t) t := by
    have hcurve : HasDerivAt (curve n) (basis i) t := by
      simpa only [one_smul] using (((hasDerivAt_id t).smul_const (basis i)).const_add (u n))
    have hderiv := ((contDiff_axisDerivative hf i j).differentiable (by simp) (curve n t)).hasFDerivAt
    exact hderiv.comp_hasDerivAt t hcurve
  have hmax (t : ℝ) : ‖F m t‖ ≤ C := (hbound i _).trans
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i))
  have hdiff := norm_iterate_fwdDiff_le_of_derivative_chain F hF hh m 0 0
    (fun t _ => by simpa only [zero_add] using hmax t)
  change ‖((fwdDiff e)^[m] (f ∘ u)) n‖ ≤ C / R ^ m
  rw [hpull]
  change ‖((fwdDiff h)^[m] (F 0)) 0‖ ≤ C / R ^ m
  simpa only [h, inv_pow, div_eq_mul_inv, mul_comm] using hdiff

/-- Dyadic rescaling gives the corresponding inverse powers of the dyadic scale. -/
theorem norm_periodicDyadicRescaled_iterate_axis_fwdDiff_le {f : Space → ℝ} {B : Set Space}
    (hB : IsCompact B) (hf : ContDiff ℝ ∞ f) (hzero : ∀ x ∉ B, f x = 0) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single i (1 : ℤ)))^[m]
        (fun n : WaveVector => f (fun j => (n j : ℝ) / periodicDyadicScale k))) n‖ ≤
        C / periodicDyadicScale k ^ m := by
  obtain ⟨C, hC, hDiff⟩ := norm_waveRescaled_iterate_axis_fwdDiff_le hB hf hzero m
  exact ⟨C, hC, fun i k n => hDiff i (periodicDyadicScale_pos k) n⟩

/-- Uniform scale-adapted coordinate differences of the Littlewood–Paley symbols. -/
theorem norm_periodicDyadicBand_iterate_axis_fwdDiff_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) (k : ℤ) (n : WaveVector),
      ‖((fwdDiff (Pi.single i (1 : ℤ)))^[m] (periodicDyadicBand k)) n‖ ≤ C / periodicDyadicScale k ^ m := by
  have hprofile (k : ℤ) : periodicDyadicBand k =
      fun n => periodicDyadicSpatialProfile (fun j => (n j : ℝ) / periodicDyadicScale k) := by
    funext n
    change dyadicAnnularProfile ((frequencyMagnitude n / periodicDyadicScale k) ^ 2) =
      dyadicAnnularProfile (∑ j : Fin 3, ((2 * Real.pi) * ((n j : ℝ) / periodicDyadicScale k)) ^ 2)
    congr 1
    rw [frequencyMagnitude, div_pow, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg _), waveLengthSq]
    simp only [mul_pow, div_pow, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  obtain ⟨C, hC, hdiff⟩ := norm_periodicDyadicRescaled_iterate_axis_fwdDiff_le
    (show IsCompact periodicDyadicSpatialBox from isCompact_Icc) contDiff_periodicDyadicSpatialProfile
    (fun _ hx => periodicDyadicSpatialProfile_eq_zero_of_notMem hx) m
  exact ⟨C, hC, fun i k n => hprofile k ▸ hdiff i k n⟩

end NavierStokes
