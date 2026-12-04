import PeriodicCoreStopping
import PeriodicRecurrentEnergy
import ShellwisePayment

/-!
# A common mask for recurrent annular visits

The marked visits in one relative shell have a finite common frequency
section. Retaining the neighboring dyadic analysis bands keeps the full
tight-frame weight of every marked terminal annulus.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

attribute [local instance] instMeasureSpaceUnitAddCircle

private theorem periodicDyadicScale_succ (k : ℤ) : periodicDyadicScale (k + 1) = 2 * periodicDyadicScale k := by
  simp [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]

/-- The neighboring analysis bands of a finite collection of annular visits. -/
noncomputable def annularVisitBands {T ν : ℝ} {u : Velocity} {base : Space}
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base) (J : Finset ℕ) : Finset ℤ :=
  J.biUnion (fun j => Finset.Icc ((w j).band - 1) ((w j).band + 1))

/-- Any analysis band meeting a marked annulus is in the common family. -/
theorem mem_annularVisitBands_of_overlap {T ν : ℝ} {u : Velocity} {base : Space}
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base) {J : Finset ℕ} {j : ℕ} (hj : j ∈ J)
    {n : WaveVector} {k : ℤ} (hn : n ∈ periodicDyadicBandModes (w j).band) (hk : n ∈ periodicDyadicBandModes k) :
    k ∈ annularVisitBands w J := by
  refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show k + 2 ≤ (w j).band by omega)) hk hn
  · by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show (w j).band + 2 ≤ k by omega)) hn hk

theorem annularVisitBands_scale_bounds {T ν R Λ : ℝ} {u : Velocity} {base : Space}
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base) {J : Finset ℕ}
    (hJ : ∀ j ∈ J, Λ ≤ (w j).paid.scale ∧ (w j).paid.scale ≤ R * Λ)
    {k : ℤ} (hk : k ∈ annularVisitBands w J) :
    Λ / 2 ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ 2 * R * Λ := by
  obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hkj
  have hl := periodicDyadicScale_succ ((w j).band - 1)
  rw [sub_add_cancel, ← (w j).scale_eq] at hl
  have hh := periodicDyadicScale_succ (w j).band
  rw [← (w j).scale_eq] at hh
  exact ⟨(by linarith only [hl, (hJ j hj).1] : Λ / 2 ≤ periodicDyadicScale ((w j).band - 1)).trans
      (periodicDyadicScale_mono hlo),
    (periodicDyadicScale_mono hhi).trans (by linarith only [hh, (hJ j hj).2])⟩

/-- A static paired soft union with one constant shoulder for each active
    scale. It has weight one half on those scales. -/
noncomputable def annularVisitSoftUnionMask (K : Finset ℤ) : PeriodicFramePhase → ℝ :=
  periodicPairedSoftUnionMask K (fun _ => ({()} : Finset Unit)) (fun _ _ _ => 0) (Real.log 2 / 2) 1

theorem annularVisitSoftUnionMask_apply (K : Finset ℤ) (z : PeriodicFramePhase) :
    annularVisitSoftUnionMask K z = if z.1 ∈ K then 1 / 2 else 0 := by
  by_cases hz : z.1 ∈ K
  · simp only [annularVisitSoftUnionMask, periodicPairedSoftUnionMask, periodicSoftUnionMask, if_pos hz, softUnionMask,
      zero_div, neg_zero, Real.exp_zero, mul_one, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((({()} : Finset Unit).product (Finset.univ : Finset Bool)).card : ℝ) = 2 := by
      norm_num [Finset.card_product, Fintype.card_bool]
    rw [hcard]
    rw [show -(2 * (Real.log 2 / 2)) = -Real.log 2 by ring, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · simp [annularVisitSoftUnionMask, periodicPairedSoftUnionMask, periodicSoftUnionMask, hz]

theorem annularVisitSoftUnionMask_measurable (K : Finset ℤ) : Measurable (annularVisitSoftUnionMask K) :=
  periodicPairedSoftUnionMask_measurable _ _ _ _ _ (fun _ _ _ _ => measurable_const)

theorem annularVisitSoftUnionMask_nonneg (K : Finset ℤ) (z : PeriodicFramePhase) : 0 ≤ annularVisitSoftUnionMask K z :=
  (periodicPairedSoftUnionMask_bounds _ _ _ (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) z).1

theorem annularVisitSoftUnionMask_abs_le_one (K : Finset ℤ) (z : PeriodicFramePhase) : |annularVisitSoftUnionMask K z| ≤ 1 :=
  periodicPairedSoftUnionMask_abs_le_one _ _ _ (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) z

noncomputable def annularVisitAntiWick (K : Finset ℤ) : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  periodicDyadicAmbientAntiWick (annularVisitSoftUnionMask K) (annularVisitSoftUnionMask_measurable K)
    (annularVisitSoftUnionMask_abs_le_one K)

private noncomputable def retainedBandWeight (K : Finset ℤ) (n : WaveVector) : ℝ≥0∞ :=
  ∑ k ∈ K, periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n

private theorem retainedBandWeight_le_one (K : Finset ℤ) {n : WaveVector} (hn : n ≠ 0) :
    retainedBandWeight K n ≤ 1 := by
  unfold retainedBandWeight
  rw [← tsum_periodicDyadicBandWeight_eq_one hn]
  exact ENNReal.sum_le_tsum _

private theorem retainedBandWeight_eq_one (K : Finset ℤ) {n : WaveVector} (hn : n ≠ 0)
    (hK : ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) : retainedBandWeight K n = 1 := by
  unfold retainedBandWeight
  rw [← tsum_periodicDyadicBandWeight_eq_one hn]
  exact (tsum_eq_sum (s := K) (fun k hk => by
    have hnot : n ∉ periodicDyadicBandModes k := fun hn' => hk (hK k hn')
    simp [periodicBandWeight, hnot])).symm

private theorem annularVisitAntiWick_quadratic_formula (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (c : WaveVector → ℂ) :
    let F := periodicModeSynthesis E c
    ENNReal.ofReal (⟪annularVisitAntiWick K F, F⟫_ℂ).re =
      ENNReal.ofReal (1 / 2 : ℝ) * (∑ n ∈ E, retainedBandWeight K n * ENNReal.ofReal (‖c n‖ ^ 2)) := by
  classical
  intro F
  let f : PeriodicMeanZeroL2 := ⟨F, (mem_periodicMeanZero F).mpr (by
    simp [F, mFourierCoeff_periodicModeSynthesis, hE₀])⟩
  let a := annularVisitSoftUnionMask K
  have haK (k : ℤ) (hk : k ∉ K) (z : PacketTorus × WaveVector) : a (k, z) = 0 := by
    change annularVisitSoftUnionMask K (k, z) = 0
    rw [annularVisitSoftUnionMask_apply, if_neg hk]
  have hcoef (k : ℤ) (n : WaveVector) :
      periodicModePower (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) F) n =
        periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n *
          (if n ∈ E then ENNReal.ofReal (‖c n‖ ^ 2) else 0) := by
    simp only [periodicModePower, mFourierCoeff_periodicFourierBand, F, mFourierCoeff_periodicModeSynthesis]
    by_cases hb : n ∈ periodicDyadicBandModes k
    · by_cases hn : n ∈ E
      · simp only [hb, hn, if_pos, periodicBandWeight, enorm_mul, mul_pow]
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs,
          ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      · simp [hn, hb]
    · simp [hb, periodicBandWeight]
  change ENNReal.ofReal (⟪periodicDyadicAmbientAntiWick a (annularVisitSoftUnionMask_measurable K)
    (annularVisitSoftUnionMask_abs_le_one K) f, (f : PeriodicSignalL2)⟫_ℂ).re = _
  rw [← sum_periodicDyadicWeightedShellPower_eq_antiWick K a (annularVisitSoftUnionMask_measurable K)
    (annularVisitSoftUnionMask_nonneg K) (annularVisitSoftUnionMask_abs_le_one K) haK f]
  calc
    _ = ∑ k ∈ K, ENNReal.ofReal (1 / 2 : ℝ) *
        (∑ n ∈ E, periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n * ENNReal.ofReal (‖c n‖ ^ 2)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [periodicDyadicWeightedShellPower_sqrt_eq _ (fun z => annularVisitSoftUnionMask_nonneg K (k, z))]
      simp only [annularVisitSoftUnionMask_apply, if_pos hk, periodicMultiscaleTransform]
      have hwindow : (∫⁻ x : PacketTorus, ‖periodicGaussianWindow (periodicDyadicScale k) x‖ₑ ^ (2 : ℕ)) = 1 :=
        by simpa only [periodicTorusMeasure] using lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sq_periodicPacketTransform,
        hwindow, mul_one, lintegral_sq_periodicSignal_eq_modes]
      congr 1
      change (∑' n, periodicModePower (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) F) n) = _
      simp_rw [hcoef]
      rw [tsum_eq_sum (s := E) (fun n hn => by simp [hn])]
      exact Finset.sum_congr rfl fun n hn => by rw [if_pos hn]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      rw [retainedBandWeight, Finset.sum_mul]

private theorem annularVisitAntiWick_quadratic_nonneg (K : Finset ℤ) (F : PeriodicMeanZeroL2) :
    0 ≤ (⟪annularVisitAntiWick K F, (F : PeriodicSignalL2)⟫_ℂ).re :=
  periodicAmbientAntiWick_quadratic_nonneg (fun k => periodicGaussianWindow (periodicDyadicScale k))
    periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ h => tsum_periodicDyadicBandWeight_eq_one h) (annularVisitSoftUnionMask K)
    (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) (annularVisitSoftUnionMask_nonneg K) F

private theorem annularVisitAntiWick_quadratic_real_formula (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : 0 ∉ E) (c : WaveVector → ℂ) :
    let F := periodicModeSynthesis E c
    (⟪annularVisitAntiWick K F, F⟫_ℂ).re =
      (1 / 2 : ℝ) * ∑ n ∈ E, (retainedBandWeight K n).toReal * ‖c n‖ ^ 2 := by
  intro F
  let f : PeriodicMeanZeroL2 := ⟨F, (mem_periodicMeanZero F).mpr (by
    simp [F, mFourierCoeff_periodicModeSynthesis, hE₀])⟩
  have hform := congrArg ENNReal.toReal (annularVisitAntiWick_quadratic_formula K E hE₀ c)
  have hfin (n : WaveVector) (hn : n ∈ E) :
      retainedBandWeight K n * ENNReal.ofReal (‖c n‖ ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ((retainedBandWeight_le_one K (fun h => hE₀ (h ▸ hn))).trans_lt ENNReal.one_lt_top).ne
      ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (annularVisitAntiWick_quadratic_nonneg K f),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ENNReal.toReal_sum hfin] at hform
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using hform

private theorem annularVisitAntiWick_quadratic_bounds (K : Finset ℤ) (E B : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hBE : B ⊆ E) (hK : ∀ n ∈ B, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) (c : WaveVector → ℂ) :
    let F := periodicModeSynthesis E c
    (1 / 2 : ℝ) * (∑ n ∈ B, ‖c n‖ ^ 2) ≤ (⟪annularVisitAntiWick K F, F⟫_ℂ).re ∧
      (⟪annularVisitAntiWick K F, F⟫_ℂ).re ≤ (1 / 2 : ℝ) * (∑ n ∈ E, ‖c n‖ ^ 2) := by
  intro F
  let f : PeriodicMeanZeroL2 := ⟨F, (mem_periodicMeanZero F).mpr (by
    simp [F, mFourierCoeff_periodicModeSynthesis, hE₀])⟩
  have hnonneg : 0 ≤ (⟪annularVisitAntiWick K F, F⟫_ℂ).re := annularVisitAntiWick_quadratic_nonneg K f
  have hform := annularVisitAntiWick_quadratic_formula K E hE₀ c
  change ENNReal.ofReal (⟪annularVisitAntiWick K F, F⟫_ℂ).re = _ at hform
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
    rw [hform, ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply mul_le_mul_right
    calc
      _ = ∑ n ∈ B, retainedBandWeight K n * ENNReal.ofReal (‖c n‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [retainedBandWeight_eq_one K (fun h => hE₀ (h ▸ hBE hn)) (hK n hn), one_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset hBE
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [hform, ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply mul_le_mul_right
    exact Finset.sum_le_sum fun n hn => mul_le_of_le_one_left' (retainedBandWeight_le_one K (fun h => hE₀ (h ▸ hn)))

/-- Complete retention of a terminal band's analysis indices gives a lower
    bound on the same static mask that bounds the reset slice from above. -/
theorem annularVisitAntiWick_energy_bounds (K : Finset ℤ) (E B : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hBE : B ⊆ E) (hK : ∀ n ∈ B, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) (w : Space → Space) :
    let F (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)
    let energy := ∑ i : Fin 3, (⟪annularVisitAntiWick K (F i), F i⟫_ℂ).re
    (1 / 2 : ℝ) * (∑ n ∈ B, velocityModeEnergy w n) ≤ energy ∧
      energy ≤ (1 / 2 : ℝ) * (∑ n ∈ E, velocityModeEnergy w n) := by
  intro F energy
  have hsum (A : Finset WaveVector) : (1 / 2 : ℝ) * (∑ n ∈ A, velocityModeEnergy w n) =
      ∑ i : Fin 3, (1 / 2 : ℝ) * ∑ n ∈ A, ‖velocityFourierCoeff w n i‖ ^ 2 := by
    simp only [velocityModeEnergy, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum B, hsum E]
  exact ⟨Finset.sum_le_sum fun i _ => (annularVisitAntiWick_quadratic_bounds K E B hE₀ hBE hK _).1,
    Finset.sum_le_sum fun i _ => (annularVisitAntiWick_quadratic_bounds K E B hE₀ hBE hK _).2⟩

noncomputable def annularVisitEnergy (K : Finset ℤ) (E : Finset WaveVector) (w : Space → Space) : ℝ :=
  let F (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)
  ∑ i : Fin 3, (⟪annularVisitAntiWick K (F i), F i⟫_ℂ).re

noncomputable def annularVisitDiffusion (K : Finset ℤ) (E : Finset WaveVector) (w : Space → Space) : ℝ :=
  let F (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)
  let D := periodicSpectralDerivative E
  ∑ i : Fin 3, ∑ j : Fin 3, (⟪annularVisitAntiWick K (D j (F i)), D j (F i)⟫_ℂ).re

/-- The static annular mask retains the same nonnegative multiplier in the
    energy and each spatial derivative, so the lower edge of the annulus
    is a coercivity bound for the masked viscous form. -/
theorem annularVisitDiffusion_ge (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    {m : ℝ} (hm : 0 ≤ m) (hlo : ∀ n ∈ E, m ≤ frequencyMagnitude n) (w : Space → Space) :
    m ^ 2 * annularVisitEnergy K E w ≤ annularVisitDiffusion K E w := by
  let F (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)
  let D := periodicSpectralDerivative E
  let Q := annularVisitAntiWick K
  let c (n : WaveVector) (i : Fin 3) := velocityFourierCoeff w n i
  let p (n : WaveVector) := (retainedBandWeight K n).toReal
  let q (n : WaveVector) (i j : Fin 3) := ‖(frequencyUnit * (n j : ℂ)) * c n i‖ ^ 2
  have hderiv (i : Fin 3) : (∑ j : Fin 3, (⟪Q (D j (F i)), D j (F i)⟫_ℂ).re) =
      (1 / 2 : ℝ) * ∑ n ∈ E, p n * (frequencyMagnitude n ^ 2 * ‖c n i‖ ^ 2) := by
    calc
      _ = ∑ j : Fin 3, (1 / 2 : ℝ) * ∑ n ∈ E, p n * q n i j := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [D, F]
        rw [periodicSpectralDerivative_synthesis]
        exact annularVisitAntiWick_quadratic_real_formula K E hE₀ _
      _ = (1 / 2 : ℝ) * ∑ n ∈ E, p n * ∑ j : Fin 3, q n i j := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro n _
        congr 1
        exact (gradientAmplitude_sq_eq_sum w n i).symm.trans (by
          simp only [gradientAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (frequencyMagnitude_nonneg _), mul_pow]; rfl)
  change m ^ 2 * (∑ i : Fin 3, (⟪Q (F i), F i⟫_ℂ).re) ≤
    ∑ i : Fin 3, ∑ j : Fin 3, (⟪Q (D j (F i)), D j (F i)⟫_ℂ).re
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hderiv i, annularVisitAntiWick_quadratic_real_formula K E hE₀ (fun n => c n i)]
  rw [← mul_assoc, mul_comm (m ^ 2), mul_assoc, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro n hn
  rw [mul_left_comm (m ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm (hlo n hn) _) (sq_nonneg _)) ENNReal.toReal_nonneg

noncomputable def annularVisitTestModes (K : Finset ℤ) (E : Finset WaveVector)
    (c : WaveVector → ComplexVelocity) : WaveVector → ComplexVelocity :=
  periodicDyadicLerayLocalizedModes E (annularVisitSoftUnionMask K)
    (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) c

noncomputable def annularVisitConvectionWork (K : Finset ℤ) (E : Finset WaveVector)
    (a b c : WaveVector → ComplexVelocity) : ℝ :=
  (periodicConvectionWork E a b (annularVisitTestModes K E c)).re

private theorem norm_sq_annularVisitAntiWick_le_quadratic (K : Finset ℤ)
    (f : PeriodicMeanZeroL2) :
    ‖annularVisitAntiWick K f‖ ^ 2 ≤ (⟪annularVisitAntiWick K f, (f : PeriodicSignalL2)⟫_ℂ).re := by
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let hg (k : ℤ) := lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)
  let hp (n : WaveVector) (hn : n ≠ 0) := tsum_periodicDyadicBandWeight_eq_one hn
  let a := annularVisitSoftUnionMask K
  let ha := annularVisitSoftUnionMask_measurable K
  let ha₁ := annularVisitSoftUnionMask_abs_le_one K
  change ‖periodicAmbientAntiWick g periodicDyadicBandModes periodicDyadicBand hg hp a ha ha₁ f‖ ^ 2 ≤
    (⟪periodicAmbientAntiWick g periodicDyadicBandModes periodicDyadicBand hg hp a ha ha₁ f,
      (f : PeriodicSignalL2)⟫_ℂ).re
  rw [periodicAmbientAntiWick_apply_meanZero]
  exact @norm_sq_antiWick_le_quadratic PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
    (periodicMultiscaleIsometry g periodicDyadicBandModes periodicDyadicBand hg hp) a ha ha₁
    (annularVisitSoftUnionMask_nonneg K) f

/-- Positivity and contraction of the static localization control the squared
    Fourier coefficients of the actual projected test by the masked energy. -/
theorem sum_sq_annularVisitTestModes_le_energy (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : 0 ∉ E) (w : Space → Space)
    (hsol : ∀ n ∈ E, waveDot n (velocityFourierCoeff w n) = 0) :
    (∑ n ∈ E, ‖annularVisitTestModes K E (velocityFourierCoeff w) n‖ ^ 2) ≤ annularVisitEnergy K E w := by
  let F (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)
  let Q := annularVisitAntiWick K
  let q (n : WaveVector) (i : Fin 3) := UnitAddTorus.mFourierCoeff (Q (F i)) n
  let v := annularVisitTestModes K E (velocityFourierCoeff w)
  have hsection (i : Fin 3) :
      periodicModeSynthesis E (fun n => lerayMode n (velocityFourierCoeff w n) i) = F i := by
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only
    rw [lerayMode_of_solenoidal (hsol n hn)]
  have hv (n : WaveVector) (hn : n ∈ E) : v n = lerayMode n (q n) := by
    simp only [v, annularVisitTestModes, periodicDyadicLerayLocalizedModes, if_pos hn, hsection]
    rfl
  have hcomp (a : ComplexVelocity) : ‖a‖ ^ 2 ≤ ∑ i : Fin 3, ‖a i‖ ^ 2 := by
    have hs : 0 ≤ ∑ i : Fin 3, ‖a i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm : ‖a‖ ≤ Real.sqrt (∑ i : Fin 3, ‖a i‖ ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      exact (Real.le_sqrt (norm_nonneg _) hs).mpr
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hs)
  have hParseval (i : Fin 3) : (∑ n ∈ E, ‖q n i‖ ^ 2) ≤ ‖Q (F i)‖ ^ 2 := by
    let f := Q (F i)
    have h := UnitAddTorus.hasSum_sq_mFourierCoeff f
    have hnorm : ‖f‖ ^ 2 = ∫ x : PacketTorus, ‖f x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
      exact integral_congr_ae (Eventually.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (f x))
    rw [← hnorm] at h
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum E fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ n ∈ E, ∑ i : Fin 3, ‖q n i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [show annularVisitTestModes K E (velocityFourierCoeff w) n = v n from rfl, hv n hn]
      exact (hcomp _).trans (sum_sq_norm_lerayMode_le n (q n))
    _ = ∑ i : Fin 3, ∑ n ∈ E, ‖q n i‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i : Fin 3, ‖Q (F i)‖ ^ 2 := Finset.sum_le_sum fun i _ => hParseval i
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      let f : PeriodicMeanZeroL2 := ⟨F i, (mem_periodicMeanZero (F i)).mpr (by
        simp [F, mFourierCoeff_periodicModeSynthesis, hE₀])⟩
      exact norm_sq_annularVisitAntiWick_le_quadratic K f

private theorem SolvesOn.continuousOn_annularVisitEnergy {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) (K : Finset ℤ) (E : Finset WaveVector) :
    ContinuousOn (fun t => annularVisitEnergy K E (fun x => u (x, t))) (Icc r s) := by
  let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
  have hF (i : Fin 3) : ContinuousOn (F i) (Icc r s) := by
    apply continuousOn_finset_sum
    intro n _
    exact ((continuous_apply i).comp_continuousOn ((hu.continuousOn_velocityFourierCoeff hs n).mono
      (Icc_subset_Icc_left hr))).smul continuousOn_const
  exact continuousOn_finset_sum _ fun i _ => Complex.continuous_re.comp_continuousOn
    (((annularVisitAntiWick K).continuous.comp_continuousOn (hF i)).inner (hF i))

noncomputable def annularVisitNormalizedTest (K : Finset ℤ) (E : Finset WaveVector)
    (scale origin : ℝ) (u : Velocity) (τ : ℝ) : WaveVector → ComplexVelocity :=
  let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
  fun n => ((scale : ℂ)⁻¹) • annularVisitTestModes K E c n

private theorem SolvesOn.continuousOn_annularVisitNormalizedTest {T ν r s scale origin : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T) (K : Finset ℤ) (E : Finset WaveVector) (n : WaveVector) :
    ContinuousOn (fun τ => annularVisitNormalizedTest K E scale origin u τ n)
      (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hmap : MapsTo (physicalTime scale origin) (Icc (normalizedTime scale origin r) (normalizedTime scale origin s))
      (Icc r s) := fun τ hτ =>
    ⟨(physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le (physicalTime_monotone scale origin hτ.1),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have htime : Continuous (physicalTime scale origin) := by unfold physicalTime; fun_prop
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs k).mono (Icc_subset_Icc_left hr)
  exact (((continuousOn_periodicLerayLocalizedModes E (annularVisitSoftUnionMask K)
    (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) c hc n).comp
    htime.continuousOn hmap).const_smul _)

private theorem normalizedConvectionPairing_re_annularVisitTest (K : Finset ℤ) (E : Finset WaveVector)
    (scale origin : ℝ) (u : Velocity) (τ : ℝ) :
    (normalizedConvectionPairing E scale origin u (annularVisitNormalizedTest K E scale origin u) τ).re =
      scale⁻¹ * annularVisitConvectionWork K E
        (velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)))
        (velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)))
        (velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))) := by
  let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
  let v := annularVisitTestModes K E c
  have hpair : fourierOutputPairing E (fullProjectedConvection c c)
      (annularVisitNormalizedTest K E scale origin u τ) =
      ((scale : ℂ)⁻¹) * periodicConvectionWork E c c v := by
    rw [periodicConvectionWork, ← periodicBandPairing_eq_inner]
    unfold fourierOutputPairing periodicBandPairing
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro i _
    simp only [annularVisitNormalizedTest, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal]
    dsimp only [v, c]
    ring
  change (fourierOutputPairing E (fullProjectedConvection c c)
    (annularVisitNormalizedTest K E scale origin u τ)).re = scale⁻¹ * (periodicConvectionWork E c c v).re
  rw [hpair, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

theorem SolvesOn.integral_normalizedConvectionPairing_re_annularVisitTest {T ν r s scale origin ratio : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (K : Finset ℤ) (E : Finset WaveVector) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let F := normalizedConvectionPairing E scale origin u (annularVisitNormalizedTest K E scale origin u)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    IntegrableOn F (Ioc a b) ∧
      IntegrableOn (normalizedHighInputPairing E scale origin ratio u (annularVisitNormalizedTest K E scale origin u))
        (Ioc a b) ∧
      (∫ τ in Ioc a b, F τ).re = scale * (∫ t in r..s, annularVisitConvectionWork K E (c t) (c t) (c t)) := by
  intro a b F c
  let G := annularVisitNormalizedTest K E scale origin u
  obtain ⟨hF, hH⟩ := hu.integrableOn_normalizedConvectionPairings (ratio := ratio)
    hscale.ne' hr hs E G (fun n _ => hu.continuousOn_annularVisitNormalizedTest hscale hr hs K E n)
  refine ⟨hF, hH, ?_⟩
  let W (t : ℝ) := annularVisitConvectionWork K E (c t) (c t) (c t)
  have heq (τ : ℝ) : (F τ).re = scale⁻¹ * W (physicalTime scale origin τ) :=
    normalizedConvectionPairing_re_annularVisitTest K E scale origin u τ
  have hchange := intervalIntegral.integral_comp_mul_add
    (a := a) (b := b) (c := scale⁻¹ ^ 2) W (pow_ne_zero _ (inv_ne_zero hscale.ne')) origin
  change (∫ τ in a..b, W (physicalTime scale origin τ)) =
    (scale⁻¹ ^ 2)⁻¹ • (∫ t in physicalTime scale origin a..physicalTime scale origin b, W t) at hchange
  have haa : physicalTime scale origin a = r := physicalTime_normalizedTime hscale.ne' _ _
  have hbb : physicalTime scale origin b = s := physicalTime_normalizedTime hscale.ne' _ _
  rw [haa, hbb, inv_pow, inv_inv, smul_eq_mul] at hchange
  calc
    _ = ∫ τ in Ioc a b, (F τ).re := (Complex.reCLM.integral_comp_comm hF).symm
    _ = scale⁻¹ * (∫ τ in a..b, W (physicalTime scale origin τ)) := by
      simp_rw [heq]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (normalizedTime_monotone scale origin hrs)]
    _ = _ := by rw [hchange, ← mul_assoc]; field_simp [hscale.ne']; rfl

/-- The static masked energy inequality retains the viscous coercivity
    from the lower edge of the annulus. -/
theorem SolvesOn.integral_annularVisitConvectionWork_le_energy_drop_sub_diffusion {T ν r s m : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (K : Finset ℤ) (E : Finset WaveVector)
    (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hE₀ : 0 ∉ E)
    (hm : 0 ≤ m) (hlo : ∀ n ∈ E, m ≤ frequencyMagnitude n) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    (∫ t in r..s, annularVisitConvectionWork K E (c t) (c t) (c t)) ≤
      (annularVisitEnergy K E (fun x => u (x, r)) - annularVisitEnergy K E (fun x => u (x, s))) / 2 -
      (ν / 2 * m ^ 2) * (∫ t in r..s, annularVisitEnergy K E (fun x => u (x, t))) := by
  intro c
  let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
  let D := periodicSpectralDerivative E
  let Q := annularVisitAntiWick K
  let dissipation (i : Fin 3) := ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re)
  obtain ⟨A₀, _, henergy⟩ := hu.integral_periodicPairedSoftUnion_energy_le_work (ι := Unit) hν hr hrs hs
  obtain ⟨C, _, henergy⟩ := henergy 0
  obtain ⟨_, _, hbalance⟩ := henergy (L := 1) (A := Real.log 2 / 2) (B := 0) (J := 0)
    le_rfl (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) le_rfl le_rfl (by simp)
    K E (fun _ => {()}) (fun _ _ _ => 0) hE hE₀ (fun _ _ _ _ _ => contDiff_const)
    (fun _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ => by simp) 0
  have hF (i : Fin 3) : ContinuousOn (F i) (Icc r s) := by
    apply continuousOn_finset_sum
    intro n _
    exact ((continuous_apply i).comp_continuousOn ((hu.continuousOn_velocityFourierCoeff hs n).mono
      (Icc_subset_Icc_left hr))).smul continuousOn_const
  have hdiffInt (i : Fin 3) : IntervalIntegrable
      (fun t => ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re) volume r s := by
    refine ContinuousOn.intervalIntegrable_of_Icc hrs ?_
    apply continuousOn_finset_sum
    intro j _
    have hD := (D j).continuous.comp_continuousOn (hF i)
    exact Complex.continuous_re.comp_continuousOn ((Q.continuous.comp_continuousOn hD).inner hD)
  have hdiff : (ν / 2 * m ^ 2) * (∫ t in r..s, annularVisitEnergy K E (fun x => u (x, t))) ≤
      ∑ i : Fin 3, dissipation i := by
    let U (t : ℝ) := annularVisitEnergy K E (fun x => u (x, t))
    let W (t : ℝ) := annularVisitDiffusion K E (fun x => u (x, t))
    have hU : IntervalIntegrable U volume r s :=
      (hu.continuousOn_annularVisitEnergy hr hs K E).intervalIntegrable_of_Icc hrs
    have hW : IntervalIntegrable W volume r s :=
      IntervalIntegrable.sum Finset.univ fun i _ => hdiffInt i
    calc
      _ = (ν / 2) * ∫ t in r..s, m ^ 2 * U t := by rw [intervalIntegral.integral_const_mul, mul_assoc]
      _ ≤ (ν / 2) * ∫ t in r..s, W t := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact intervalIntegral.integral_mono_on hrs (hU.const_mul _) hW
          (fun t _ => annularVisitDiffusion_ge K E hE₀ hm hlo (fun x => u (x, t)))
      _ = _ := by
        dsimp only [W, annularVisitDiffusion, dissipation, F, D, Q, c]
        rw [intervalIntegral.integral_finset_sum (fun i _ => hdiffInt i), Finset.mul_sum]
  simp only [mul_zero, zero_mul, zero_div] at hbalance
  change (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 + dissipation i)) +
    (∫ t in r..s, annularVisitConvectionWork K E (c t) (c t) (c t)) ≤ 0 at hbalance
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at hbalance
  change annularVisitEnergy K E (fun x => u (x, s)) / 2 - annularVisitEnergy K E (fun x => u (x, r)) / 2 +
    (∑ i : Fin 3, dissipation i) + (∫ t in r..s, annularVisitConvectionWork K E (c t) (c t) (c t)) ≤ 0 at hbalance
  linarith only [hbalance, hdiff]

/-- For the same mask the diffusion can be discarded when only the signed
    energy difference is needed. -/
theorem SolvesOn.integral_annularVisitConvectionWork_le_energy_drop {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (K : Finset ℤ) (E : Finset WaveVector)
    (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hE₀ : 0 ∉ E) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    (∫ t in r..s, annularVisitConvectionWork K E (c t) (c t) (c t)) ≤
      (annularVisitEnergy K E (fun x => u (x, r)) - annularVisitEnergy K E (fun x => u (x, s))) / 2 := by
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, sub_zero] using
    hu.integral_annularVisitConvectionWork_le_energy_drop_sub_diffusion hν hr hrs hs K E hE hE₀ le_rfl
      (fun n _ => frequencyMagnitude_nonneg n)

/-- The first annular energy crossing spends a fixed amount of negative
    convection work in a backward window of length at most `4 / ν` in
    normalized time. A lower energy slice gives the work by energy
    growth. If the energy stays above that slice, viscosity gives the
    work on the whole trial window. -/
theorem SolvesOn.annularVisit_short_work_at_first_crossing {T ν r s scale d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hd : 0 < d) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (K : Finset ℤ) (E : Finset WaveVector) (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hE₀ : 0 ∉ E)
    (hlo : ∀ n ∈ E, scale / 2 ≤ frequencyMagnitude n)
    (hreset : scale * annularVisitEnergy K E (fun x => u (x, r)) < 2 * d)
    (hterm : 4 * d ≤ scale * annularVisitEnergy K E (fun x => u (x, s))) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∃ q ∈ Ioc r s, scale * annularVisitEnergy K E (fun x => u (x, q)) = 4 * d ∧
      (∀ t ∈ Ico r q, scale * annularVisitEnergy K E (fun x => u (x, t)) < 4 * d) ∧
      ∃ a ∈ Ico r q, scale ^ 2 * (q - a) ≤ 4 / ν ∧
        (∀ t ∈ Icc a q, scale * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d) ∧
        d ≤ -scale * (∫ t in a..q, annularVisitConvectionWork K E (c t) (c t) (c t)) := by
  intro c
  let U (t : ℝ) := annularVisitEnergy K E (fun x => u (x, t))
  let W (t : ℝ) := annularVisitConvectionWork K E (c t) (c t) (c t)
  have hstart : scale * U r < 4 * d := by linarith only [hreset, hd]
  obtain ⟨q, hq, hhit, hfirst⟩ := exists_first_crossing hrs
    ((hu.continuousOn_annularVisitEnergy hr hs K E).const_mul scale) hstart hterm
  refine ⟨q, hq, hhit, hfirst, ?_⟩
  have hqT := hq.2.trans_lt hs
  let Δ := (4 / ν) / scale ^ 2
  let v := max r (q - Δ)
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  have hv : v < q := max_lt hq.1 (sub_lt_self _ hΔ)
  have hlen : scale ^ 2 * (q - v) ≤ 4 / ν := by
    calc
      _ ≤ scale ^ 2 * (q - (q - Δ)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right r _) q) (sq_nonneg _)
      _ = _ := by rw [sub_sub_cancel]; dsimp only [Δ]; field_simp [hscale.ne']
  have hcap (a : ℝ) (ha : r ≤ a) (t : ℝ) (ht : t ∈ Icc a q) : scale * U t ≤ 4 * d := by
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact (hfirst t ⟨ha.trans ht.1, hlt⟩).le
    · exact hhit.le
  by_cases hlow : ∃ a ∈ Icc v q, scale * U a ≤ 2 * d
  · obtain ⟨a, ha, haU⟩ := hlow
    have hra : r ≤ a := (le_max_left _ _).trans ha.1
    have haq : a < q := ha.2.lt_of_ne (fun h => by subst a; linarith only [haU, hhit, hd])
    refine ⟨a, ⟨hra, haq⟩, ?_, hcap a hra, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left ha.1 q) (sq_nonneg _)).trans hlen
    · have hwork := mul_le_mul_of_nonneg_left
        (hu.integral_annularVisitConvectionWork_le_energy_drop (r := a) hν (hr.trans hra) haq.le hqT K E hE hE₀) hscale.le
      change scale * (∫ t in a..q, W t) ≤ scale * ((U a - U q) / 2) at hwork
      change d ≤ -scale * (∫ t in a..q, W t)
      linarith only [hwork, haU, hhit]
  · push Not at hlow
    have hvEq : v = q - Δ := max_eq_right (le_of_not_gt fun h => by
      have heq : v = r := max_eq_left h.le
      exact (hlow r ⟨heq.le, hq.1.le⟩).not_ge hreset.le)
    have hvLen : q - v = Δ := by rw [hvEq, sub_sub_cancel]
    have hrv : r ≤ v := le_max_left _ _
    refine ⟨v, ⟨hrv, hv⟩, hlen, hcap v hrv, ?_⟩
    have hU : IntervalIntegrable U volume v q :=
      (hu.continuousOn_annularVisitEnergy (hr.trans hrv) hqT K E).intervalIntegrable_of_Icc hv.le
    have hInt : (q - v) * ((2 * d) / scale) ≤ ∫ t in v..q, U t := by
      calc
        _ = ∫ _ in v..q, (2 * d) / scale := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ _ := intervalIntegral.integral_mono_on hv.le intervalIntegrable_const hU (fun t ht =>
          (div_le_iff₀ hscale).mpr ((hlow t ht).le.trans_eq (mul_comm _ _)))
    have hdiff : d ≤ (scale * (ν / 2 * (scale / 2) ^ 2)) * (∫ t in v..q, U t) := by
      calc
        _ = (scale * (ν / 2 * (scale / 2) ^ 2)) * ((q - v) * ((2 * d) / scale)) := by
          rw [hvLen]
          dsimp only [Δ]
          field_simp [hscale.ne', hν.ne']
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hInt (by positivity)
    have hwork := mul_le_mul_of_nonneg_left
      (hu.integral_annularVisitConvectionWork_le_energy_drop_sub_diffusion (r := v) hν (hr.trans hrv)
        hv.le hqT K E hE hE₀ (by positivity) hlo) hscale.le
    change scale * (∫ t in v..q, W t) ≤ scale * ((U v - U q) / 2 -
      (ν / 2 * (scale / 2) ^ 2) * (∫ t in v..q, U t)) at hwork
    change d ≤ -scale * (∫ t in v..q, W t)
    linarith only [hwork, hdiff, hcap v hrv v ⟨le_rfl, hv.le⟩, hhit]

private theorem sum_norm_annularVisitNormalizedTest_le {T ν r s scale origin B A : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 1 ≤ scale) (hB : 0 ≤ B) (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : s < T)
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hfreq : ∀ n ∈ E, frequencyMagnitude n ≤ B * scale)
    (hcap : ∀ t ∈ Icc r s, scale * annularVisitEnergy K E (fun x => u (x, t)) ≤ A)
    {τ : ℝ} (hτ : τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) :
    (∑ n ∈ E, ‖annularVisitNormalizedTest K E scale origin u τ n‖) ≤ Real.sqrt ((2 * B + 3) ^ 3 * A) := by
  have hpos : 0 < scale := zero_lt_one.trans_le hscale
  let t := physicalTime scale origin τ
  let w (x : Space) := u (x, t)
  let v := annularVisitTestModes K E (velocityFourierCoeff w)
  let G := annularVisitNormalizedTest K E scale origin u τ
  have ht : t ∈ Icc r s :=
    ⟨(physicalTime_normalizedTime hpos.ne' origin r).symm.trans_le (physicalTime_monotone scale origin hτ.1),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hpos.ne' origin s)⟩
  have hw := hu.smoothPeriodicSolenoidal_slice ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
  have henergy := sum_sq_annularVisitTestModes_le_energy K E hE₀ w
    (fun n _ => velocityFourierCoeff_solenoidal hw n)
  have hsub : E ⊆ waveBox ⌈B * scale⌉₊ := by
    intro n hn
    apply mem_waveBox.mpr
    intro i
    have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hnorm : Real.sqrt (waveLengthSq n) ≤ frequencyMagnitude n :=
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) hπ).trans_eq (by rw [frequencyMagnitude, mul_comm])
    exact (wave_coordinate_le n i).trans (hnorm.trans ((hfreq n hn).trans (Nat.le_ceil _)))
  have hcard : (E.card : ℝ) ≤ (2 * B + 3) ^ 3 * scale ^ 3 := by
    refine (show (E.card : ℝ) ≤ ((waveBox ⌈B * scale⌉₊).card : ℝ) from
      by exact_mod_cast Finset.card_le_card hsub).trans ?_
    simpa only [Nat.cast_zero, mul_zero, add_zero, Nat.add_zero] using card_enlarged_waveBox_le 0 hB hscale
  have htest (n : WaveVector) : ‖G n‖ = scale⁻¹ * ‖v n‖ := by
    change ‖((scale : ℂ)⁻¹) • v n‖ = _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hG : (∑ n ∈ E, ‖G n‖ ^ 2) ≤ A / scale ^ 3 := by
    simp_rw [htest, mul_pow, ← Finset.mul_sum]
    calc
      _ ≤ scale⁻¹ ^ 2 * annularVisitEnergy K E w := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
      _ = (scale ^ 3)⁻¹ * (scale * annularVisitEnergy K E w) := by field_simp [hpos.ne']
      _ ≤ (scale ^ 3)⁻¹ * A := mul_le_mul_of_nonneg_left (hcap t ht) (by positivity)
      _ = _ := by rw [div_eq_inv_mul]
  have hsq : (∑ n ∈ E, ‖G n‖) ^ 2 ≤ (E.card : ℝ) * (∑ n ∈ E, ‖G n‖ ^ 2) := by
    simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq E (fun n => ‖G n‖) (fun _ => (1 : ℝ))
  apply (Real.le_sqrt (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mpr
  calc
    _ ≤ (E.card : ℝ) * (∑ n ∈ E, ‖G n‖ ^ 2) := hsq
    _ ≤ ((2 * B + 3) ^ 3 * scale ^ 3) * (A / scale ^ 3) :=
      mul_le_mul hcard hG (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by field_simp [hpos.ne']

/-- On a capped annular work interval an input cutoff at a fixed frequency
    ratio costs at most half the charge unless the interval pays the
    corresponding multiple of the reciprocal scale. -/
theorem SolvesOn.annularVisit_capped_work_payment_or_fixedRatio {T ν r s scale B ratio d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 1 ≤ scale) (hB : 0 < B) (hsep : 2 * B ≤ ratio) (hd : 0 < d)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : 0 ∉ E)
    (hfreq : ∀ n ∈ E, frequencyMagnitude n ≤ B * scale)
    (hcap : ∀ t ∈ Icc r s, scale * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      d ≤ -scale * (∫ t in r..s, annularVisitConvectionWork K E (c t) (c t) (c t))) :
    let A := Real.sqrt ((2 * B + 3) ^ 3 * (4 * d))
    let floor := (d * ν * ratio ^ 2 / (288 * B * A)) * scale⁻¹
    let G := annularVisitNormalizedTest K E scale r u
    floor ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal ∨
      d / 2 ≤ -(∫ τ in Ioc (normalizedTime scale r r) (normalizedTime scale r s),
        normalizedLowInputPairing E scale r ratio u G τ).re := by
  intro A floor G
  have hpos : 0 < scale := zero_lt_one.trans_le hscale
  have hA : 0 < A := by dsimp only [A]; positivity
  apply or_iff_not_imp_left.mpr
  intro hpay
  let F := normalizedConvectionPairing E scale r u G
  let I := Ioc (normalizedTime scale r r) (normalizedTime scale r s)
  let H := normalizedHighInputPairing E scale r ratio u G
  let L := normalizedLowInputPairing E scale r ratio u G
  obtain ⟨hF, hH, hwork⟩ := hu.integral_normalizedConvectionPairing_re_annularVisitTest
    (origin := r) (ratio := ratio) hpos hr hrs hs K E
  have hreal : d ≤ -(∫ τ in I, F τ).re := by
    change d ≤ -(∫ τ in Ioc (normalizedTime scale r r) (normalizedTime scale r s),
      normalizedConvectionPairing E scale r u (annularVisitNormalizedTest K E scale r u) τ).re
    rw [hwork]
    simpa only [neg_mul] using hcharge
  have hG : ∀ᵐ τ ∂volume.restrict I, (∑ n ∈ E, ‖G τ n‖) ≤ A := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact sum_norm_annularVisitNormalizedTest_le hu hscale hB.le (by positivity) hr hs K E hE₀ hfreq hcap
      (Ioc_subset_Icc_self hτ)
  have hratio : 0 < ratio := (mul_pos (by norm_num) hB).trans_le hsep
  have hhigh := highInputCharge_le_physical_dissipation hu hν hpos hratio hB.le hsep
    hr hrs hs base E hfreq G hH hG
  let P := (dissipationMeasure T ν base u (Ioc r s)).toReal
  let factor := (144 * B * A / ratio ^ 2) * scale
  have hsmall : ‖∫ τ in I, H τ‖ ≤ d / 2 := by
    calc
      _ ≤ factor * (P / ν) := hhigh
      _ ≤ factor * (floor / ν) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (lt_of_not_ge hpay).le hν.le) (by dsimp only [factor]; positivity)
      _ = _ := by
        dsimp only [factor, floor]
        field_simp [hB.ne', hratio.ne', hpos.ne', hA.ne', hν.ne']
        norm_num
  have hsplit : ∀ᵐ τ ∂volume.restrict I, F τ = L τ + H τ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact normalizedConvectionPairing_eq_low_add_high hu
      (physicalTime_mem_Ico hpos.ne' hr hs (Ioc_subset_Icc_self hτ)) E G
  have hL : IntegrableOn L I := (hF.sub hH).congr (hsplit.mono fun τ hτ => by
    change F τ - H τ = L τ
    rw [hτ, add_sub_cancel_right])
  have hint := (integral_congr_ae hsplit).trans (integral_add hL hH)
  have hhighRe : -(∫ τ in I, H τ).re ≤ d / 2 :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hsmall)
  rw [hint, Complex.add_re] at hreal
  change d / 2 ≤ -(∫ τ in I, L τ).re
  linarith only [hreal, hhighRe]

/-- A cutoff at `C * scale * Real.sqrt scale` makes the payment threshold
    independent of the root scale. -/
theorem SolvesOn.annularVisit_capped_work_payment_or_lowInput {T ν r s scale B C d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 1 ≤ scale) (hB : 0 < B) (hsep : 2 * B ≤ C) (hd : 0 < d)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : 0 ∉ E)
    (hfreq : ∀ n ∈ E, frequencyMagnitude n ≤ B * scale)
    (hcap : ∀ t ∈ Icc r s, scale * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      d ≤ -scale * (∫ t in r..s, annularVisitConvectionWork K E (c t) (c t) (c t))) :
    let A := Real.sqrt ((2 * B + 3) ^ 3 * (4 * d))
    let floor := d * ν * C ^ 2 / (288 * B * A)
    let G := annularVisitNormalizedTest K E scale r u
    floor ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal ∨
      d / 2 ≤ -(∫ τ in Ioc (normalizedTime scale r r) (normalizedTime scale r s),
        normalizedLowInputPairing E scale r (C * Real.sqrt scale) u G τ).re := by
  intro A floor G
  have hpos : 0 < scale := zero_lt_one.trans_le hscale
  have hroot : 1 ≤ Real.sqrt scale := (Real.le_sqrt zero_le_one hpos.le).mpr (by simpa using hscale)
  have hC : 0 < C := (mul_pos (by norm_num) hB).trans_le hsep
  have hrsep : 2 * B ≤ C * Real.sqrt scale := hsep.trans (le_mul_of_one_le_right hC.le hroot)
  have hfloor : (d * ν * (C * Real.sqrt scale) ^ 2 / (288 * B * A)) * scale⁻¹ = floor := by
    dsimp only [floor]
    rw [mul_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
  rcases hu.annularVisit_capped_work_payment_or_fixedRatio hν hscale hB hrsep hd
    hr hrs hs base K E hE₀ hfreq hcap hcharge with h | h
  · exact Or.inl (hfloor ▸ h)
  · exact Or.inr h

/-- At the first crossing the energy cap is automatic. The work from the
    reset therefore satisfies the same payment-or-cutoff alternative. -/
theorem SolvesOn.annularVisit_first_crossing_payment_or_lowInput {T ν r s scale B C d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 1 ≤ scale) (hB : 0 < B) (hsep : 2 * B ≤ C) (hd : 0 < d)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (K : Finset ℤ) (E : Finset WaveVector)
    (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hE₀ : 0 ∉ E)
    (hfreq : ∀ n ∈ E, frequencyMagnitude n ≤ B * scale)
    (hreset : scale * annularVisitEnergy K E (fun x => u (x, r)) < 2 * d)
    (hterm : 4 * d ≤ scale * annularVisitEnergy K E (fun x => u (x, s))) :
    let A := Real.sqrt ((2 * B + 3) ^ 3 * (4 * d))
    let floor := d * ν * C ^ 2 / (288 * B * A)
    let G := annularVisitNormalizedTest K E scale r u
    ∃ q ∈ Ioc r s, scale * annularVisitEnergy K E (fun x => u (x, q)) = 4 * d ∧
      (∀ t ∈ Ico r q, scale * annularVisitEnergy K E (fun x => u (x, t)) < 4 * d) ∧
      (floor ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal ∨
        d / 2 ≤ -(∫ τ in Ioc (normalizedTime scale r r) (normalizedTime scale r q),
          normalizedLowInputPairing E scale r (C * Real.sqrt scale) u G τ).re) := by
  intro A floor G
  have hpos : 0 < scale := zero_lt_one.trans_le hscale
  have hstart : scale * annularVisitEnergy K E (fun x => u (x, r)) < 4 * d := by linarith
  obtain ⟨q, hq, hfrontier, hfirst⟩ := exists_first_crossing hrs
    ((hu.continuousOn_annularVisitEnergy hr hs K E).const_mul scale) hstart hterm
  have hqT := hq.2.trans_lt hs
  refine ⟨q, hq, hfrontier, hfirst, ?_⟩
  have hcap (t : ℝ) (ht : t ∈ Icc r q) :
      scale * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d := by
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact (hfirst t ⟨ht.1, hlt⟩).le
    · exact hfrontier.le
  have henergy := mul_le_mul_of_nonneg_left
    (hu.integral_annularVisitConvectionWork_le_energy_drop hν hr hq.1.le hqT K E hE hE₀) hpos.le
  apply hu.annularVisit_capped_work_payment_or_lowInput hν hscale hB hsep hd hr hq.1.le hqT base K E hE₀ hfreq hcap
  dsimp only
  linarith only [henergy, hreset, hfrontier]

/-- At the annular first crossing a root-independent payment can also
    come from positive charges in the high input shells. In the absence
    of that payment the whole positive tail fits the budget and the
    truncated signed pairing keeps its charge. -/
theorem SolvesOn.annularVisit_first_crossing_payment_or_shellwise_lowInput {T ν r s scale B C d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 1 ≤ scale) (hB : 0 < B) (hsep : 2 * B ≤ C) (hd : 0 < d)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (K : Finset ℤ) (E : Finset WaveVector)
    (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hE₀ : 0 ∉ E)
    (hfreq : ∀ n ∈ E, frequencyMagnitude n ≤ B * scale)
    (hreset : scale * annularVisitEnergy K E (fun x => u (x, r)) < 2 * d)
    (hterm : 4 * d ≤ scale * annularVisitEnergy K E (fun x => u (x, s))) :
    let A := Real.sqrt ((2 * B + 3) ^ 3 * (4 * d))
    let floor := d * ν * C ^ 2 / (288 * B * A)
    let G := annularVisitNormalizedTest K E scale r u
    let ratio := C * Real.sqrt scale
    ∃ q ∈ Ioc r s, scale * annularVisitEnergy K E (fun x => u (x, q)) = 4 * d ∧
      (∀ t ∈ Ico r q, scale * annularVisitEnergy K E (fun x => u (x, t)) < 4 * d) ∧
      (floor ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal ∨
        (d / 2 ≤ -(∫ τ in Ioc (normalizedTime scale r r) (normalizedTime scale r q),
          normalizedLowInputPairing E scale r ratio u G τ).re) ∧
        Summable (normalizedInputShellCharge E scale r ratio r q u G (-1)) ∧
        (∑' j, normalizedInputShellCharge E scale r ratio r q u G (-1) j) < d / 2) := by
  intro A floor G ratio
  obtain ⟨q, hq, hhit, hfirst, hresult⟩ := hu.annularVisit_first_crossing_payment_or_lowInput
    hν hscale hB hsep hd hr hrs hs base K E hE hE₀ hfreq hreset hterm
  refine ⟨q, hq, hhit, hfirst, ?_⟩
  by_cases hpay : floor ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal
  · exact Or.inl hpay
  refine Or.inr ⟨hresult.resolve_left hpay, ?_⟩
  have hpos := zero_lt_one.trans_le hscale
  have hqT := hq.2.trans_lt hs
  have hA : 0 < A := by dsimp only [A]; positivity
  have hcap (t : ℝ) (ht : t ∈ Icc r q) : scale * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d := by
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact (hfirst t ⟨ht.1, hlt⟩).le
    · exact hhit.le
  have hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale r r) (normalizedTime scale r q)),
      (∑ n ∈ E, ‖G τ n‖) ≤ A := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc (normalizedTime scale r r) (normalizedTime scale r q)) from
      measurableSet_Ioc)] with τ hτ
    exact sum_norm_annularVisitNormalizedTest_le hu hscale hB.le (by positivity) hr hqT K E hE₀ hfreq hcap
      (Ioc_subset_Icc_self hτ)
  have hC : 0 < C := (mul_pos (by norm_num : 0 < (2 : ℝ)) hB).trans_le hsep
  have hsqrt : 1 ≤ Real.sqrt scale := (Real.le_sqrt zero_le_one hpos.le).mpr (by simpa using hscale)
  have hratio : 0 < ratio := mul_pos hC (Real.sqrt_pos.mpr hpos)
  have hsep' : 2 * B ≤ ratio := hsep.trans (le_mul_of_one_le_right hC.le hsqrt)
  obtain ⟨hsum, hbound⟩ := summable_normalizedInputShellCharge_with_bound hu hν hpos hratio hB.le hsep'
    hr hq.1.le hqT base E hfreq G (-1) (by simp)
    (fun n _ => hu.continuousOn_annularVisitNormalizedTest hpos hr hqT K E n) hG
  refine ⟨hsum, hbound.trans_lt ?_⟩
  calc
    _ < (144 * B * A / ratio ^ 2) * scale * (floor / ν) := mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (lt_of_not_ge hpay) hν) (by positivity)
    _ = _ := by
      dsimp only [floor, ratio]
      rw [mul_pow, Real.sq_sqrt hpos.le]
      field_simp [hB.ne', hA.ne', hpos.ne', hν.ne', hC.ne']
      all_goals ring

/-- The finite interaction work keeps the same test and cuts the two input
    slots at a common Fourier bound. -/
noncomputable def annularVisitCutoffWork (K : Finset ℤ) (E : Finset WaveVector)
    (cutoff : ℕ) (c : WaveVector → ComplexVelocity) : ℝ := by
  classical
  let cut (n : WaveVector) := if n ∈ waveBox cutoff then c n else 0
  exact annularVisitConvectionWork K E cut cut c

/-- A single input cutoff retains at least half the normalized work at
    every end time in a fixed regular block with the specified charge. -/
theorem SolvesOn.eventually_annularVisitCutoffWork_charge {T ν r s scale d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) (hscale : 0 < scale) (hd : 0 < d) (K : Finset ℤ) (E : Finset WaveVector) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∀ᶠ cutoff in atTop, ∀ q ∈ Icc r s,
      d ≤ -scale * (∫ t in r..q, annularVisitConvectionWork K E (c t) (c t) (c t)) →
      d / 2 ≤ -scale * (∫ t in r..q, annularVisitCutoffWork K E cutoff (c t)) := by
  intro c
  have hlim := hu.tendstoUniformlyOn_integral_periodicLocalizedConvection_waveBox hr hs E (annularVisitSoftUnionMask K)
    (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K)
  have htol : 0 < d / 2 / scale := div_pos (half_pos hd) hscale
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim _ htol] with cutoff hcut q hq hcharge
  have hdist := hcut q hq
  change dist (∫ t in r..q, annularVisitConvectionWork K E (c t) (c t) (c t))
    (∫ t in r..q, annularVisitCutoffWork K E cutoff (c t)) < d / 2 / scale at hdist
  rw [Real.dist_eq] at hdist
  have hdiff := mul_lt_mul_of_pos_left (abs_lt.mp hdist).1 hscale
  rw [show scale * -(d / 2 / scale) = -(d / 2) by field_simp [hscale.ne'], mul_sub] at hdiff
  linarith only [hcharge, hdiff]

/-- After a fixed regular reset, a recurrent shell admits a single static
    mask retaining the frontier at every marked visit. The reset energy
    tends to zero in the same normalization, so the integrated nonlinear
    work is negative by a uniform amount at each of those visits. -/
theorem SolvesOn.recurrent_annular_visit_work_after_fixed_reset {T ν R t₀ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hR : 1 < R) (ht₀ : t₀ ∈ Ico 0 T)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop)
    (N : ℕ) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    let d := (annularFourierFrontier ν) ^ 2 / (8 * R)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∀ᶠ k in atTop, ∃ J : Finset ℕ, (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
      let K := annularVisitBands w J
      let E := K.biUnion periodicDyadicBandModes
      (∀ n ∈ E, Λ k / 2 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 8 * R * Λ k) ∧
      Λ k * annularVisitEnergy K E (fun x => u (x, t₀)) < 2 * d ∧
      ∀ j ∈ J, t₀ < (w j).paid.left ∧ 4 * d ≤ Λ k * annularVisitEnergy K E (fun x => u (x, (w j).paid.right)) ∧
        d ≤ -Λ k * (∫ t in t₀..(w j).paid.right, annularVisitConvectionWork K E (c t) (c t) (c t)) := by
  classical
  intro scale Λ d c
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hΛ (k : ℕ) : scale (roots k) ≤ Λ k :=
    le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le)
  have hΛpos (k : ℕ) := (w (roots k)).paid.scalePositive.trans_le (hΛ k)
  have hΛlim : Tendsto Λ atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) b] with k hk
    exact hk.trans (hΛ k)
  have hmono : StrictMono (fun j => (w j).paid.left) := strictMono_nat_of_lt_succ fun j =>
    (w j).paid.leftLtRight.trans (hchrono j)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp hright).1 t₀ ht₀.2)
  have ht₀left (j : ℕ) (hj : m + 1 ≤ j) : t₀ < (w j).paid.left :=
    ((hm m le_rfl).trans (hchrono m)).trans_le (hmono.monotone hj)
  let w₀ (x : Space) := u (x, t₀)
  let D := cellIntegral base (gradientSquared w₀)
  have hw₀ := hu.smoothPeriodicSolenoidal_slice ht₀
  have hd : 0 < d := div_pos (sq_pos_of_pos (annularFourierFrontier_pos hν)) (by positivity)
  have hsmall : ∀ᶠ k in atTop, (Λ k)⁻¹ * (2 * D) < 2 * d := by
    have h := (tendsto_inv_atTop_zero.comp hΛlim).mul_const (2 * D)
    rw [zero_mul] at h
    exact (tendsto_order.mp h).2 _ (by positivity)
  filter_upwards [tendsto_atTop.mp hvisit N, hsmall, tendsto_atTop.mp hroots.tendsto_atTop (m + 1)] with k hN hsmall hk
  let J := (relativeShell_finite hscale R (roots k) (shell k)).toFinset
  let K := annularVisitBands w J
  let E := K.biUnion periodicDyadicBandModes
  have hJ (j : ℕ) : j ∈ J ↔ j ∈ RelativeShell scale R (roots k) (shell k) := Set.Finite.mem_toFinset _
  have hJscale (j : ℕ) (hj : j ∈ J) : Λ k ≤ scale j ∧ scale j ≤ R * Λ k :=
    ⟨((hJ j).mp hj).2.1, by simpa only [Λ, pow_succ', mul_assoc] using ((hJ j).mp hj).2.2.le⟩
  have hE (l : ℤ) (hl : l ∈ K) : periodicDyadicBandModes l ⊆ E := fun n hn => Finset.mem_biUnion.mpr ⟨l, hl, hn⟩
  have hE₀ : 0 ∉ E := by
    intro hn
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hn
    exact periodicDyadicBandModes_zero_notMem l hl
  have hband (n : WaveVector) (hn : n ∈ E) : Λ k / 2 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 8 * R * Λ k := by
    obtain ⟨l, hl, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hlo, hhi⟩ := annularVisitBands_scale_bounds w hJscale hl
    obtain ⟨hnlo, hnhi⟩ := mem_periodicDyadicBandModes.mp hn
    exact ⟨hlo.trans hnlo.le, by linarith only [hhi, hnhi]⟩
  have hcard : N ≤ J.card := by
    have heq := Set.ncard_eq_toFinset_card (RelativeShell scale R (roots k) (shell k)) (relativeShell_finite hscale R (roots k) (shell k))
    exact hN.trans_eq heq
  have hreset : Λ k * annularVisitEnergy K E w₀ < 2 * d := by
    apply lt_of_le_of_lt _ hsmall
    have hmask := (annularVisitAntiWick_energy_bounds K E ∅ hE₀ (Finset.empty_subset E) (by simp) w₀).2
    have htail := velocityModeEnergy_sum_le_highVelocityEnergy hw₀.1.continuous hw₀.2.1 E (fun n hn => (hband n hn).1)
    have hgrad := highVelocityEnergy_le_gradient hw₀.1 hw₀.2.1 (div_pos (hΛpos k) (by norm_num : 0 < (2 : ℝ))) base
    have h := mul_le_mul_of_nonneg_left (hmask.trans (mul_le_mul_of_nonneg_left (htail.trans hgrad) (by norm_num))) (hΛpos k).le
    have heq : Λ k * ((1 / 2 : ℝ) * (((Λ k / 2) ^ 2)⁻¹ * D)) = (Λ k)⁻¹ * (2 * D) := by
      field_simp [(hΛpos k).ne']
    exact h.trans_eq heq
  refine ⟨J, by ext j; simpa only [Finset.mem_coe] using hJ j, hcard, hband, hreset, ?_⟩
  intro j hj
  have hj₀ := ht₀left j (hk.trans ((hJ j).mp hj).1)
  have hjt : t₀ < (w j).paid.right := hj₀.trans (w j).paid.leftLtRight
  let O := periodicDyadicBandModes (w j).band
  have hKj : (w j).band ∈ K := Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_Icc.mpr (by constructor <;> omega)⟩
  let wj (x : Space) := u (x, (w j).paid.right)
  have hterminal : 4 * d ≤ Λ k * annularVisitEnergy K E wj := by
    have hretain : (1 / 2 : ℝ) * (∑ n ∈ O, velocityModeEnergy wj n) ≤ annularVisitEnergy K E wj :=
      (annularVisitAntiWick_energy_bounds K E O hE₀ (hE _ hKj)
        (fun n hn l hl => mem_annularVisitBands_of_overlap w hj hn hl) wj).1
    have hone : (annularFourierFrontier ν) ^ 2 / R ≤ Λ k * ∑ n ∈ O, velocityModeEnergy wj n := by
      apply (div_le_iff₀ hR₀).mpr
      calc
        _ = scale j * ∑ n ∈ O, velocityModeEnergy wj n := (w j).hit
        _ ≤ (R * Λ k) * ∑ n ∈ O, velocityModeEnergy wj n :=
          mul_le_mul_of_nonneg_right (hJscale j hj).2 (Finset.sum_nonneg fun n _ => velocityModeEnergy_nonneg wj n)
        _ = _ := by ring
    calc
      _ = (1 / 2 : ℝ) * ((annularFourierFrontier ν) ^ 2 / R) := by dsimp only [d]; ring
      _ ≤ (1 / 2 : ℝ) * (Λ k * ∑ n ∈ O, velocityModeEnergy wj n) := mul_le_mul_of_nonneg_left hone (by norm_num)
      _ = Λ k * ((1 / 2 : ℝ) * ∑ n ∈ O, velocityModeEnergy wj n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hretain (hΛpos k).le
  have hwork := mul_le_mul_of_nonneg_left
    (hu.integral_annularVisitConvectionWork_le_energy_drop hν ht₀.1 hjt.le (w j).paid.rightLtTerminal K E hE hE₀) (hΛpos k).le
  refine ⟨hj₀, hterminal, ?_⟩
  change Λ k * (∫ t in t₀..(w j).paid.right, annularVisitConvectionWork K E (c t) (c t) (c t)) ≤
    Λ k * ((annularVisitEnergy K E w₀ - annularVisitEnergy K E wj) / 2) at hwork
  have hdist : Λ k * ((annularVisitEnergy K E w₀ - annularVisitEnergy K E wj) / 2) =
      (Λ k * annularVisitEnergy K E w₀ - Λ k * annularVisitEnergy K E wj) / 2 := by ring
  rw [hdist] at hwork
  linarith only [hwork, hreset, hterminal]

/-- There is a regular reset beyond which the high-input alternative cannot
    pay its fixed physical cost. Every sufficiently late recurrent shell then
    has a first crossing with a charged interaction of inputs below the
    scale-dependent cutoff, before any of the shell's marked terminal times. -/
theorem SolvesOn.recurrent_annular_lowInput_after_small_dissipation_reset {T ν R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hR : 1 < R)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    let d := (annularFourierFrontier ν) ^ 2 / (8 * R)
    ∃ r ∈ Ico 0 T, ∀ N : ℕ, ∀ᶠ k in atTop,
      ∃ J : Finset ℕ, (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
        let K := annularVisitBands w J
        let E := K.biUnion periodicDyadicBandModes
        ∃ q ∈ Ioo r T, (∀ j ∈ J, q ≤ (w j).paid.right) ∧
          Λ k * annularVisitEnergy K E (fun x => u (x, q)) = 4 * d ∧
          (∀ t ∈ Ico r q, Λ k * annularVisitEnergy K E (fun x => u (x, t)) < 4 * d) ∧
          d / 2 ≤ -(∫ τ in Ioc (normalizedTime (Λ k) r r) (normalizedTime (Λ k) r q),
            normalizedLowInputPairing E (Λ k) r (16 * R * Real.sqrt (Λ k)) u
              (annularVisitNormalizedTest K E (Λ k) r u) τ).re := by
  classical
  intro scale Λ d
  let B := 8 * R
  let C := 16 * R
  let A := Real.sqrt ((2 * B + 3) ^ 3 * (4 * d))
  let floor := d * ν * C ^ 2 / (288 * B * A)
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hB : 0 < B := by dsimp only [B]; positivity
  have hd : 0 < d := div_pos (sq_pos_of_pos (annularFourierFrontier_pos hν)) hB
  have hfloor : 0 < floor := by dsimp only [floor, A, C]; positivity
  have hT := ((w 0).paid.leftNonneg.trans_lt (w 0).paid.leftLtRight).trans (w 0).paid.rightLtTerminal
  haveI := dissipationMeasure_finite hu hν.le base
  obtain ⟨r, hr, htail⟩ := exists_reset_dissipation_lt hu hν.le hT hfloor base
  have hΛ (k : ℕ) : scale (roots k) ≤ Λ k :=
    le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le)
  have hΛone : ∀ᶠ k in atTop, 1 ≤ Λ k :=
    (tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) 1).mono fun k hk => hk.trans (hΛ k)
  refine ⟨r, hr, fun N => ?_⟩
  filter_upwards [hu.recurrent_annular_visit_work_after_fixed_reset hν hR hr w hchrono hscale hright
    roots shell hroots hvisit (N + 1), hΛone] with k hk hOne
  obtain ⟨J, hJ, hcard, hfreq, hreset, hvisits⟩ := hk
  let K := annularVisitBands w J
  let E := K.biUnion periodicDyadicBandModes
  have hE (l : ℤ) (hl : l ∈ K) : periodicDyadicBandModes l ⊆ E := fun n hn =>
    Finset.mem_biUnion.mpr ⟨l, hl, hn⟩
  have hE₀ : 0 ∉ E := fun hn => by
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hn
    exact periodicDyadicBandModes_zero_notMem l hl
  have hJne : J.Nonempty := Finset.card_pos.mp (Nat.zero_lt_succ N |>.trans_le hcard)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image J (fun i => (w i).paid.right) hJne
  have hterm := (hvisits j hj).2.1
  have hrs := ((hvisits j hj).1.trans (w j).paid.leftLtRight).le
  have hs := (w j).paid.rightLtTerminal
  have hsep : 2 * B ≤ C := by dsimp only [B, C]; linarith
  obtain ⟨q, hq, henergy, hfirst, hpay | hlow⟩ :=
    hu.annularVisit_first_crossing_payment_or_lowInput hν hOne hB hsep hd hr.1 hrs hs base K E hE hE₀
      (fun n hn => (hfreq n hn).2) hreset hterm
  · have hsub : Ioc r q ⊆ Ioo r T := fun _ ht => ⟨ht.1, ht.2.trans_lt (hq.2.trans_lt hs)⟩
    exact ((hpay.trans (ENNReal.toReal_mono (measure_ne_top (dissipationMeasure T ν base u) _) (measure_mono hsub))).not_gt
      htail).elim
  · exact ⟨J, hJ, (Nat.le_succ N).trans hcard, q, ⟨hq.1, hq.2.trans_lt hs⟩,
      fun i hi => hq.2.trans (hmin i hi), henergy, hfirst, hlow⟩

end NavierStokes
