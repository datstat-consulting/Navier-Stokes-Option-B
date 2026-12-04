import PeriodicFloorTaylor

/-!
# Fourier transposition of the floor Taylor remainder

The first input contributes its exact Taylor remainder in the physical
chart. The other input and the localized output keep their original
selector. The two input frequencies therefore stay in the fixed floor
cutoff.
-/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- A Fourier character after subtracting its constant and linear
    terms at the chart center. -/
noncomputable def modeCharacterTaylorRemainder (n : WaveVector) (center x : Space) : ℂ :=
  modeCharacter n x - modeCharacter n center - modeCharacter n center * modePhase n (x - center)

private theorem fderiv_scalarPolynomial_apply (D : Finset WaveVector) (d : WaveVector → ℂ) (x y : Space) :
    fderiv ℝ (scalarPolynomial D d) x y = ∑ n ∈ D, d n * (modeCharacter n x * modePhase n y) := by
  have hn (n : WaveVector) : HasFDerivAt (fun z => d n * modeCharacter n z)
      ((d n * modeCharacter n x) • modePhase n) x := by
    have h := (hasFDerivAt_modeCharacter n x).const_mul (d n)
    convert h using 1
    exact ContinuousLinearMap.ext fun z => mul_assoc _ _ _
  have hd : fderiv ℝ (scalarPolynomial D d) x = ∑ n ∈ D, (d n * modeCharacter n x) • modePhase n :=
    (HasFDerivAt.fun_sum fun n _ => hn n).fderiv
  rw [hd, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_assoc]

private theorem ofReal_periodicLowFrequencyVelocity_apply {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (M : ℝ) (x : Space) (j : Fin 3) :
    (periodicLowFrequencyVelocity M u x j : ℂ) =
      scalarPolynomial (annularCutoffModes M) (fun n => velocityFourierCoeff u n j) x := by
  classical
  let D := annularCutoffModes M
  let c (n : WaveVector) := if n ∈ D then velocityFourierCoeff u n else 0
  have hc : Summable (fun n => ‖c n‖) :=
    summable_of_ne_finset_zero (s := D) fun n hn => by simp [c, hn]
  have hreal (n : WaveVector) : c (-n) = conjugateVelocity (c n) := by
    have hneg : -n ∈ D ↔ n ∈ D := by
      simp only [D, mem_annularCutoffModes, neg_ne_zero, frequencyMagnitude_neg]
    by_cases hn : n ∈ D
    · simpa only [c, if_pos hn, if_pos (hneg.mpr hn)] using velocityFourierCoeff_hermitian hu n
    · simp only [c, if_neg hn, if_neg (fun h => hn (hneg.mp h)), conjugateVelocity_zero]
  have hf : velocityFourierSeries c x j = scalarPolynomial D (fun n => velocityFourierCoeff u n j) x := by
    change (∑' n, c n j * modeCharacter n x) = _
    rw [tsum_eq_sum (s := D) fun n hn => by simp [c, hn]]
    exact Finset.sum_congr rfl fun n hn => by simp [c, hn]
  apply Complex.ext
  · simp [periodicLowFrequencyVelocity]
  · rw [← hf, Complex.ofReal_im, velocityFourierSeries_im_zero hc hreal]

private theorem ofReal_fderiv_periodicLowFrequencyVelocity_apply {u : Space → Space}
    (hu : SmoothPeriodicSolenoidal u) (M : ℝ) (center y : Space) (i : Fin 3) :
    (fderiv ℝ (periodicLowFrequencyVelocity M u) center y i : ℂ) =
      ∑ n ∈ annularCutoffModes M, velocityFourierCoeff u n i * (modeCharacter n center * modePhase n y) := by
  let U := periodicLowFrequencyVelocity M u
  let d (n : WaveVector) := velocityFourierCoeff u n i
  let D := annularCutoffModes M
  let P := scalarPolynomial D d
  let L := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)
  have hLU : L ∘ U = P := funext fun y => ofReal_periodicLowFrequencyVelocity_apply hu M y i
  have hDeriv : fderiv ℝ P center = L.comp (fderiv ℝ U center) := by
    rw [← hLU]
    exact (L.hasFDerivAt.comp center
      (((smooth_periodicLowFrequencyVelocity M u).differentiable (by simp) center).hasFDerivAt)).fderiv
  have hApply : (fderiv ℝ U center y i : ℂ) = fderiv ℝ P center y :=
    (congrArg (fun A : Space →L[ℝ] ℂ => A y) hDeriv).symm
  exact hApply.trans (fderiv_scalarPolynomial_apply D d center y)

/-- Taylor subtraction acts on the Fourier characters without
    increasing the frequency support of the velocity input. -/
theorem periodicLowFrequencyVelocity_taylor_eq_sum {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (M : ℝ) (center x : Space) (i : Fin 3) :
    (spatialAffineRemainder (periodicLowFrequencyVelocity M u) center (x - center) i : ℂ) =
      ∑ n ∈ annularCutoffModes M, velocityFourierCoeff u n i * modeCharacterTaylorRemainder n center x := by
  simp only [spatialAffineRemainder, add_sub_cancel, Pi.sub_apply, Complex.ofReal_sub,
    ofReal_periodicLowFrequencyVelocity_apply hu, ofReal_fderiv_periodicLowFrequencyVelocity_apply hu,
    scalarPolynomial, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by unfold modeCharacterTaylorRemainder; ring

/-- Test a modified input character against a physical receiver mode. -/
noncomputable def periodicFloorMoment (φ : WaveVector → Space → ℂ) (n k : WaveVector) : ℂ :=
  ∫ x in periodicCell 0, modeCharacter (-k) x * φ n x

private theorem continuousOn_periodicFloorMoment {I : Set ℝ} {φ : ℝ → WaveVector → Space → ℂ}
    (n k : WaveVector) (hφ : ContinuousOn (fun tx : ℝ × Space => φ tx.1 n tx.2) (I ×ˢ univ)) :
    ContinuousOn (fun t => periodicFloorMoment (φ t) n k) I := by
  let η (x : Space) := max (0 : ℝ) (min 1 (2 - ‖x‖))
  have hη : Continuous η := continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hηcell (x : Space) (hx : x ∈ periodicCell 0) : η x = 1 := by
    have hx' : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 j)]
      simpa using hx.2 j
    simp only [η, min_eq_left (show 1 ≤ 2 - ‖x‖ by linarith), max_eq_right zero_le_one]
  let g (t : ℝ) (x : Space) := (η x : ℂ) * (modeCharacter (-k) x * φ t n x)
  have hg : ContinuousOn (Function.uncurry g) (I ×ˢ (univ : Set Space)) :=
    ((Complex.continuous_ofReal.comp (hη.comp continuous_snd)).continuousOn).mul
      (((smooth_modeCharacter (-k)).continuous.comp continuous_snd).continuousOn.mul hφ)
  have hsupp (t : ℝ) (x : Space) (_ : t ∈ I) (hx : x ∉ Metric.closedBall 0 2) : g t x = 0 := by
    have hnorm : 2 < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hzero : η x = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hnorm.le))
    simp only [g, hzero, Complex.ofReal_zero, zero_mul]
  refine (continuousOn_integral_of_compact_support (μ := volume.restrict (periodicCell 0))
    (isCompact_closedBall (0 : Space) 2) hg hsupp).congr fun t _ => ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp [g, hηcell x hx]

/-- The Taylor remainder on one character, tested on the selected spatial core. -/
noncomputable def periodicFloorTaylorMoment (center : Space) (χ : Space → ℝ) (n k : WaveVector) : ℂ :=
  ∫ x in periodicCell 0, (χ x : ℂ) * modeCharacter (-k) x * modeCharacterTaylorRemainder n center x

private theorem continuous_modeCharacterTaylorRemainder (n : WaveVector) (center : Space) :
    Continuous (modeCharacterTaylorRemainder n center) :=
  ((smooth_modeCharacter n).continuous.sub continuous_const).sub
    (continuous_const.mul ((modePhase n).continuous.comp (continuous_id.sub continuous_const)))

private theorem periodicFloorTaylorMoment_integrable (center : Space) {χ : Space → ℝ} (hχ : Continuous χ)
    (n k : WaveVector) :
    IntegrableOn (fun x => (χ x : ℂ) * modeCharacter (-k) x * modeCharacterTaylorRemainder n center x) (periodicCell 0) :=
  (((Complex.continuous_ofReal.comp hχ).mul (smooth_modeCharacter (-k)).continuous).mul
    (continuous_modeCharacterTaylorRemainder n center)).continuousOn.integrableOn_compact isCompact_Icc

private theorem norm_cellIntegral_le_of_supported_on_ball {g : Space → ℂ} {B R : ℝ} {center : Space}
    (hg : IntegrableOn g (periodicCell 0)) (hpoint : ∀ x ∈ periodicCell 0, ‖g x‖ ≤ B)
    (hsupp : ∀ x ∈ periodicCell 0, x ∉ Metric.closedBall center R → g x = 0) :
    ‖∫ x in periodicCell 0, g x‖ ≤ B * (volume : Measure Space).real (periodicCell 0 ∩ Metric.closedBall center R) := by
  let core := periodicCell 0 ∩ Metric.closedBall center R
  have hcoreCell : core ⊆ periodicCell 0 := inter_subset_left
  have hmeas : MeasurableSet core := measurableSet_Icc.inter measurableSet_closedBall
  have hrestrict : (∫ x in periodicCell 0, g x) = ∫ x in core, g x := by
    calc
      _ = ∫ x in periodicCell 0, core.indicator g x := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        by_cases hxcore : x ∈ core
        · rw [Set.indicator_of_mem hxcore]
        · rw [Set.indicator_of_notMem hxcore, hsupp x hx (fun h => hxcore ⟨hx, h⟩)]
      _ = _ := by rw [integral_indicator hmeas, Measure.restrict_restrict_of_subset hcoreCell]
  rw [hrestrict]
  calc
    _ ≤ ∫ x in core, ‖g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in core, B := setIntegral_mono_on (hg.mono_set hcoreCell).norm
      ((cell_integrable continuous_const 0).mono_set hcoreCell) hmeas (fun x hx => hpoint x hx.1)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

private theorem norm_periodicFloorTaylorMoment_le {M R : ℝ} (hM : 0 ≤ M)
    (center : Space) {χ : Space → ℝ} (hχ : Continuous χ) (n k : WaveVector) (hn : frequencyMagnitude n ≤ M)
    (hχ₁ : ∀ x ∈ periodicCell 0, |χ x| ≤ 1) (hcore : ∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R) :
    ‖periodicFloorTaylorMoment center χ n k‖ ≤
      (3 * M) ^ 2 * R ^ 2 * (volume : Measure Space).real (periodicCell 0 ∩ Metric.closedBall center R) := by
  have hmode (x : Space) : ‖modeCharacterTaylorRemainder n center x‖ ≤ (3 * M) ^ 2 * ‖x - center‖ ^ 2 := by
    have h := norm_scalarPolynomial_affine_remainder_le ({n} : Finset WaveVector) (fun _ => 1)
      hM (fun m hm => (Finset.mem_singleton.mp hm).symm ▸ hn) center x
    rw [fderiv_scalarPolynomial_apply] at h
    simpa only [scalarPolynomial, modeCharacterTaylorRemainder, Finset.sum_singleton, one_mul, norm_one, mul_one] using h
  let g (x : Space) := (χ x : ℂ) * modeCharacter (-k) x * modeCharacterTaylorRemainder n center x
  let B := (3 * M) ^ 2 * R ^ 2
  have hg : IntegrableOn g (periodicCell 0) := periodicFloorTaylorMoment_integrable center hχ n k
  have hpoint (x : Space) (hx : x ∈ periodicCell 0) : ‖g x‖ ≤ B := by
    by_cases hz : χ x = 0
    · simpa only [g, hz, Complex.ofReal_zero, zero_mul, norm_zero] using
        (mul_nonneg (sq_nonneg (3 * M)) (sq_nonneg R))
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_modeCharacter, mul_one]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ x hx)).trans ((hmode x).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcore x hx hz) 2) (sq_nonneg _)
  refine norm_cellIntegral_le_of_supported_on_ball hg hpoint (fun x hx hout => ?_)
  have hχx : χ x = 0 := by
    by_contra h
    exact hout (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hcore x hx h)
  simp only [hχx, Complex.ofReal_zero, zero_mul]

private theorem real_volume_taylor_core_le (center : Space) (R : ℝ) :
    (volume : Measure Space).real (periodicCell 0 ∩ Metric.closedBall center R) ≤ min 1 ((2 * |R|) ^ 3) := by
  let box : Set Space := Icc (fun i => center i - |R|) (fun i => center i + |R|)
  have hcell : (volume : Measure Space).real (periodicCell 0) = 1 := by
    simp [periodicCell, Measure.real, Real.volume_Icc_pi]
  have hbox : (volume : Measure Space).real box = (2 * |R|) ^ 3 := by
    have hwidth (i : Fin 3) : center i + |R| - (center i - |R|) = 2 * |R| := by ring
    simp [box, Measure.real, Real.volume_Icc_pi, hwidth, ENNReal.toReal_pow, abs_nonneg]
  apply le_min
  · rw [← hcell]
    exact ENNReal.toReal_mono (isCompact_Icc.measure_lt_top (μ := volume)).ne (measure_mono inter_subset_left)
  · rw [← hbox]
    refine ENNReal.toReal_mono (isCompact_Icc.measure_lt_top (μ := volume)).ne (measure_mono fun x hx => ?_)
    have hd : ‖x - center‖ ≤ |R| := by
      have hdist := Metric.mem_closedBall.mp hx.2
      rw [dist_eq_norm] at hdist
      exact hdist.trans (le_abs_self R)
    have hcoord (i : Fin 3) : |x i - center i| ≤ |R| := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (x - center) i).trans hd
    exact ⟨fun i => by
      exact sub_le_comm.mp ((abs_sub_le_iff.mp (hcoord i)).2), fun i => by
      exact (sub_le_iff_le_add.mp ((abs_sub_le_iff.mp (hcoord i)).1)).trans_eq (add_comm _ _)⟩

private theorem continuousOn_periodicFloorTaylorMoment {I : Set ℝ} (center : ℝ → Space)
    (hc : ContinuousOn center I) (χ : ℝ × Space → ℝ) (hχ : ContinuousOn χ (I ×ˢ univ))
    (C : Set Space) (hC : IsCompact C) (hsupp : ∀ t ∈ I, ∀ x ∉ C, χ (t, x) = 0) (n k : WaveVector) :
    ContinuousOn (fun t => periodicFloorTaylorMoment (center t) (fun x => χ (t, x)) n k) I := by
  let J := I ×ˢ (univ : Set Space)
  let g (t : ℝ) (x : Space) := (χ (t, x) : ℂ) * modeCharacter (-k) x * modeCharacterTaylorRemainder n (center t) x
  have hcenter : ContinuousOn (fun z : ℝ × Space => center z.1) J :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hphase (j : WaveVector) : ContinuousOn (fun z : ℝ × Space => modeCharacter j z.2) J :=
    ((smooth_modeCharacter j).continuous.comp continuous_snd).continuousOn
  have hCphase : ContinuousOn (fun z : ℝ × Space => modeCharacter n (center z.1)) J :=
    (smooth_modeCharacter n).continuous.comp_continuousOn hcenter
  have hDphase : ContinuousOn (fun z : ℝ × Space => modePhase n (z.2 - center z.1)) J :=
    (modePhase n).continuous.comp_continuousOn (continuous_snd.continuousOn.sub hcenter)
  have hrem : ContinuousOn (fun z : ℝ × Space => modeCharacterTaylorRemainder n (center z.1) z.2) J :=
    ((hphase n).sub hCphase).sub (hCphase.mul hDphase)
  have hg : ContinuousOn (Function.uncurry g) J :=
    ((Complex.continuous_ofReal.comp_continuousOn hχ).mul (hphase (-k))).mul hrem
  exact continuousOn_integral_of_compact_support (μ := volume.restrict (periodicCell 0)) hC hg
    (fun t x ht hx => by simp only [hsupp t ht x hx, Complex.ofReal_zero, zero_mul])

set_option maxHeartbeats 780000 in
private theorem cellIntegral_realFourierPacket_pair_modes
    (D L : Finset WaveVector) (c d : WaveVector → ComplexVelocity)
    (g : Space → Space) (hg : Continuous g) (φ : WaveVector → Space → ℂ)
    (hφ : ∀ n, Continuous (φ n)) (hmode : ∀ x i, (g x i : ℂ) = ∑ n ∈ D, c n i * φ n x) :
    cellIntegral 0 (fun x => dotVelocity (realFourierPacket L d x) (g x)) =
      ∑ i : Fin 3, (∑ n ∈ D, c n i * ∑ k ∈ L, d k i * periodicFloorMoment φ n k).re := by
  let W (i : Fin 3) (x : Space) := realFourierPacket L d x i * g x i
  have hW (i : Fin 3) : Continuous (W i) :=
    ((continuous_apply i).comp (smooth_realFourierPacket L d).continuous).mul ((continuous_apply i).comp hg)
  change cellIntegral 0 (fun x => ∑ i : Fin 3, W i x) = _
  rw [cellIntegral_sum 0 W hW]
  refine Finset.sum_congr rfl fun i _ => ?_
  let F (n k : WaveVector) (x : Space) :=
    (c n i * d k i) * (modeCharacter (-k) x * φ n x)
  have hF (n k : WaveVector) : IntegrableOn (F n k) (periodicCell 0) :=
    ((((smooth_modeCharacter (-k)).continuous.mul (hφ n)).continuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact (periodicCell 0)))).const_mul (c n i * d k i)
  have hsum : IntegrableOn (fun x => ∑ n ∈ D, ∑ k ∈ L, F n k x) (periodicCell 0) :=
    integrable_finset_sum _ fun n _ => integrable_finset_sum _ fun k _ => hF n k
  have hpoint (x : Space) : W i x = (∑ n ∈ D, ∑ k ∈ L, F n k x).re := by
    have he := (hmode x i).symm
    have hr : (∑ n ∈ D, ∑ k ∈ L, F n k x) =
        (∑ k ∈ L, d k i * modeCharacter (-k) x) * ∑ n ∈ D, c n i * φ n x := by
      symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [F]
      ring
    rw [hr, he]
    simp only [W, realFourierPacket, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hIntEq (n k : WaveVector) : (∫ x in periodicCell 0, F n k x) =
      (c n i * d k i) * periodicFloorMoment φ n k := integral_const_mul _ _
  unfold cellIntegral
  simp_rw [hpoint]
  have hRe : (∫ x in periodicCell 0, (∑ n ∈ D, ∑ k ∈ L, F n k x).re) =
      (∫ x in periodicCell 0, ∑ n ∈ D, ∑ k ∈ L, F n k x).re :=
    Complex.reCLM.integral_comp_comm hsum
  rw [hRe, integral_finset_sum _ (fun n _ => integrable_finset_sum _ fun k _ => hF n k)]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finset_sum _ (fun k _ => hF n k), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (hIntEq n k).trans (mul_assoc _ _ _)

/-- Replace the first input by its tested Fourier moments in the finite
    two-input source kernel. -/
noncomputable def periodicFloorMomentSourceTest (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity)
    (moment : WaveVector → WaveVector → ℂ) : PhysicalPeriodicSource :=
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let P := (annularCutoffModes M).product (Finset.univ : Finset (Fin 3))
  let Q := low.product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  finitePeriodicSourceTest 1 (P.product Q) (fun z => ∑ k ∈ low,
    periodicSectionSourceKernel S F F v w ((k, z.1.2), z.2) * moment z.1.1 k)

/-- Transpose the physical Taylor subtraction to the first input. -/
noncomputable def periodicFloorTaylorSourceTest (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity)
    (center : Space) (χ : Space → ℝ) : PhysicalPeriodicSource :=
  periodicFloorMomentSourceTest M S N E hE₀ a ha ha₁ w c (periodicFloorTaylorMoment center χ)

theorem periodicFloorMomentSourceTest_repr_eq_zero_of_notMem
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) (moment : WaveVector → WaveVector → ℂ)
    (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs (annularCutoffModes M)) :
    physicalPeriodicSourceBasis.repr (periodicFloorMomentSourceTest M S N E hE₀ a ha ha₁ w c moment) z = 0 := by
  apply finitePeriodicSourceTest_one_repr_eq_zero_of_notMem
  intro h
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp h
  obtain ⟨hd, hM⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hr).1
  exact hz (mem_sourceInputPairs.mpr ⟨(Finset.mem_product.mp hl).1,
    mem_annularCutoffModes.mpr ⟨fun he => hE₀ (he ▸ Finset.filter_subset _ _ hd), hM⟩⟩)

theorem periodicFloorTaylorSourceTest_repr_eq_zero_of_notMem
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) (center : Space) (χ : Space → ℝ)
    (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs (annularCutoffModes M)) :
    physicalPeriodicSourceBasis.repr (periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w c center χ) z = 0 :=
  periodicFloorMomentSourceTest_repr_eq_zero_of_notMem M S N E hE₀ a ha ha₁ w c (periodicFloorTaylorMoment center χ) z hz

theorem continuousOn_periodicFloorMomentSourceTest {I : Set ℝ}
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (c : ℝ → WaveVector → ComplexVelocity) (hcont : ∀ n, ContinuousOn (fun t => c t n) I)
    (moment : ℝ → WaveVector → WaveVector → ℂ) (hmoment : ∀ n k, ContinuousOn (fun t => moment t n k) I) :
    ContinuousOn (fun t => periodicFloorMomentSourceTest M S N E hE₀ a ha ha₁ w (c t) (moment t)) I := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (d t)
  let F := periodicSolenoidalSectionLinear E hE₀
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hcont n
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd
  apply continuousOn_finitePeriodicSourceTest_one
  intro z _
  exact continuousOn_finset_sum _ fun k _ =>
    (continuousOn_periodicSectionSourceKernel S F F v hv w hw hw₁ ((k, z.1.2), z.2)).mul
      (hmoment z.1.1 k)

theorem continuousOn_periodicFloorTaylorSourceTest {I : Set ℝ}
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (c : ℝ → WaveVector → ComplexVelocity) (hcont : ∀ n, ContinuousOn (fun t => c t n) I)
    (center : ℝ → Space) (hc : ContinuousOn center I) (χ : ℝ × Space → ℝ) (hχ : ContinuousOn χ (I ×ˢ univ))
    (C : Set Space) (hC : IsCompact C) (hsupp : ∀ t ∈ I, ∀ x ∉ C, χ (t, x) = 0) :
    ContinuousOn (fun t => periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w (c t) (center t) (fun x => χ (t, x))) I :=
  continuousOn_periodicFloorMomentSourceTest M S N E hE₀ a ha ha₁ w hw hw₁ c hcont _
    (continuousOn_periodicFloorTaylorMoment center hc χ hχ C hC hsupp)

set_option maxHeartbeats 1400000 in
/-- Uniform norm bound for a first-input moment with prescribed size. -/
theorem SolvesOn.exists_uniform_floorMomentSourceTest_bound {T ν M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (N : ℕ) :
    ∃ B > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (moment : WaveVector → WaveVector → ℂ) (size : ℝ), 0 ≤ size →
      (∀ n ∈ annularCutoffModes M, ∀ k, ‖moment n k‖ ≤ size) →
      ‖periodicFloorMomentSourceTest M S N E hE₀ a ha ha₁ w (velocityFourierCoeff (fun x => u (x, t))) moment‖ ≤
        B * size := by
  obtain ⟨C₀, hC₀, hkernel⟩ := exists_norm_periodicSectionSourceKernel_le_of_residual N
  obtain ⟨C₁, hC₁, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let modes := annularCutoffModes M
  let V := C₁ * Real.sqrt (cellEnergy 0 u₀)
  let Y := (modes.card : ℝ) * (C₀ * V)
  let weight (z : PeriodicSourceIndex) := (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹
  let Z := ∑ z ∈ sourceInputPairs modes, weight z
  have hV : 0 ≤ V := mul_nonneg hC₁ (Real.sqrt_nonneg _)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hwgt (z : PeriodicSourceIndex) : 0 ≤ weight z :=
    inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun z _ => hwgt z
  refine ⟨1 + Y * Real.sqrt Z, by positivity, ?_⟩
  intro t ht K S E hE₀ hK hS a ha ha₁ haK w hw moment size hsize hmoment
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let P := modes.product (Finset.univ : Finset (Fin 3))
  let Q := low.product (Finset.univ : Finset (Fin 3))
  let c := velocityFourierCoeff (fun x => u (x, t))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let H (z : PeriodicSourceIndex) := ∑ k ∈ low,
    periodicSectionSourceKernel S F F v w ((k, z.1.2), z.2) * moment z.1.1 k
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hlow : low ⊆ modes := by
    intro n hn
    obtain ⟨hD, hnM⟩ := Finset.mem_filter.mp hn
    exact mem_annularCutoffModes.mpr ⟨fun h => hE₀ (h ▸ hDE hD), hnM⟩
  have hsubset : P.product Q ⊆ sourceInputPairs modes := fun z hz => by
    obtain ⟨hz₀, hz₁⟩ := Finset.mem_product.mp hz
    exact mem_sourceInputPairs.mpr ⟨(Finset.mem_product.mp hz₀).1, hlow (Finset.mem_product.mp hz₁).1⟩
  have hv (j : Fin 3) : ‖v j‖ ≤ V :=
    hloc K E hE₀ hK a ha ha₁ haK d _ (Real.sqrt_nonneg _)
      (fun i => hu.norm_cutSolenoidalSection_le_initial hν ht D E hE₀ hDE i) j
  have htest (z : PeriodicSourceIndex) (hz : z ∈ P.product Q) : ‖H z‖ ≤ Y * size := by
    let B := C₀ * V * size
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hzM := (mem_sourceInputPairs.mp (hsubset hz)).1
    calc
      _ ≤ ∑ k ∈ low, ‖periodicSectionSourceKernel S F F v w ((k, z.1.2), z.2) *
          moment z.1.1 k‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ low, B := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hkernel K S E hE₀ hK hS a ha ha₁ haK v w hw V hV hv false false _)
          (hmoment z.1.1 hzM k)
          (norm_nonneg _) (mul_nonneg hC₀ hV)
      _ = (low.card : ℝ) * B := by simp [nsmul_eq_mul]
      _ ≤ (modes.card : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hlow) hB
      _ = _ := by dsimp only [Y, B]; ring
  have hzero (z : PeriodicSourceIndex) (hz : z ∈ P.product Q) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₀, hz₁⟩ := mem_sourceInputPairs.mp (hsubset hz)
    exact ⟨(mem_annularCutoffModes.mp hz₀).1, (mem_annularCutoffModes.mp hz₁).1⟩
  change ‖finitePeriodicSourceTest 1 (P.product Q) H‖ ≤ (1 + Y * Real.sqrt Z) * size
  have hscale : 0 ≤ Y * size := mul_nonneg hY hsize
  refine (show ‖finitePeriodicSourceTest 1 (P.product Q) H‖ ≤ (Y * size) * Real.sqrt Z from ?_).trans ?_
  · apply le_of_sq_le_sq _ (mul_nonneg hscale (Real.sqrt_nonneg _))
    rw [norm_sq_finitePeriodicSourceTest zero_lt_one _ hzero, one_pow, one_mul,
      mul_pow, Real.sq_sqrt hZ]
    calc
      _ ≤ ∑ z ∈ P.product Q, (Y * size) ^ 2 * weight z := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (htest z hz) 2) (hwgt z)
      _ ≤ ∑ z ∈ sourceInputPairs modes, (Y * size) ^ 2 * weight z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun z _ _ => mul_nonneg (sq_nonneg _) (hwgt z))
      _ = _ := (Finset.mul_sum _ _ _).symm
  · calc
      _ = (Y * Real.sqrt Z) * size := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hsize

/-- Include the quadratic Taylor factor and the volume of the chart core. -/
theorem SolvesOn.exists_uniform_floorTaylorSourceTest_core_bound {T ν M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 0 ≤ M) (N : ℕ) :
    ∃ B > (0 : ℝ), ∀ R : ℝ, ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (center : Space) (χ : Space → ℝ), Continuous χ → (∀ x ∈ periodicCell 0, |χ x| ≤ 1) →
      (∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R) →
      ‖periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w (velocityFourierCoeff (fun x => u (x, t))) center χ‖ ≤
        B * (R ^ 2 * min 1 ((2 * |R|) ^ 3)) := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_floorMomentSourceTest_bound (M := M) hν N
  refine ⟨B * (1 + (3 * M) ^ 2), by positivity, ?_⟩
  intro R t ht K S E hE₀ hK hS a ha ha₁ haK w hw center χ hχ hb hcore
  let size := R ^ 2 * min 1 ((2 * |R|) ^ 3)
  have hsize : 0 ≤ size := by dsimp only [size]; positivity
  have hmoment (n : WaveVector) (hn : n ∈ annularCutoffModes M) (k : WaveVector) :
      ‖periodicFloorTaylorMoment center χ n k‖ ≤ (1 + (3 * M) ^ 2) * size := by
    have h := norm_periodicFloorTaylorMoment_le hM center hχ n k (mem_annularCutoffModes.mp hn).2 hb hcore
    refine h.trans ((mul_le_mul_of_nonneg_left (real_volume_taylor_core_le center R) (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hsize
  exact (htest t ht K S E hE₀ hK hS a ha ha₁ haK w hw _ _ (by positivity) hmoment).trans_eq
    (by rw [mul_assoc])

set_option maxHeartbeats 3800000 in
/-- A moment bounded by its input frequency times a fixed coefficient
    gives a source norm controlled by the physical floor. -/
theorem exists_norm_floorMomentSourceTest_le_floor_power :
    ∃ C > (0 : ℝ), ∀ (M : ℝ), 1 ≤ M → ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
      (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity) (V : ℝ), 0 ≤ V →
      (∀ j, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁
        (fun n => if n ∈ retainedRegistryInputModes N E then c n else 0) j‖ ≤ V) →
      ∀ (moment : WaveVector → WaveVector → ℂ) (W : ℝ), 0 ≤ W →
      (∀ n ∈ annularCutoffModes M, ∀ k, ‖moment n k‖ ≤ frequencyMagnitude n * W) →
      ‖periodicFloorMomentSourceTest M S N E hE₀ a ha ha₁ w c moment‖ ≤ C * M ^ 6 * W * V := by
  classical
  obtain ⟨C, hC, hconv⟩ := exists_norm_periodicSolenoidalInputAnalysisSum_le_weighted
  refine ⟨500 * (1 + C), by positivity, ?_⟩
  intro M hM S N E hE₀ a ha ha₁ w hw hw₁ c V hV hv moment W hW hmoment
  let modes := annularCutoffModes M
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let indices := (Finset.univ : Finset (Fin 3))
  let P := modes.product indices
  let Q := low.product indices
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let kernel := periodicSectionSourceKernel S F F v w
  let H (z : PeriodicSourceIndex) := ∑ k ∈ low, kernel ((k, z.1.2), z.2) * moment z.1.1 k
  let power (f : WaveVector → ComplexVelocity) :=
    ∑ n ∈ E, ∑ j : Fin 3, (frequencyMagnitude n ^ 2 * ‖f n j‖) ^ 2
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hE : low ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hlow (n : WaveVector) (hn : n ∈ low) : n ≠ 0 ∧ frequencyMagnitude n ≤ M :=
    ⟨fun h => hE₀ (h ▸ hE hn), (Finset.mem_filter.mp hn).2⟩
  have hmode : low ⊆ modes := fun n hn => mem_annularCutoffModes.mpr (hlow n hn)
  have hcount : (low.card : ℝ) ≤ modes.card := by exact_mod_cast Finset.card_le_card hmode
  have hfreq (n : WaveVector) (hn : n ≠ 0) : 0 < frequencyMagnitude n :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos hn))
  let bound := 2 * C * M ^ 3 * Real.sqrt (modes.card : ℝ) * W * V
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hrow (x : WaveVector × Fin 3) (hx : x.1 ∈ modes) :
      Real.sqrt (∑ y ∈ Q, ‖H (x, y) / (frequencyMagnitude y.1 : ℂ)‖ ^ 2) ≤
        bound * frequencyMagnitude x.1 := by
    have hxω := frequencyMagnitude_nonneg x.1
    let row (y : WaveVector × Fin 3) := H (x, y) / (frequencyMagnitude y.1 : ℂ)
    let mass := ∑ y ∈ Q, ‖row y‖ ^ 2
    let left (n : WaveVector) : ComplexVelocity := if n ∈ low then Pi.single x.2 (moment x.1 n) else 0
    let dual (n : WaveVector) (j : Fin 3) : ℂ :=
      if n ∈ low then (starRingEnd ℂ) (row (n, j)) / (frequencyMagnitude n : ℂ) else 0
    have hmass : 0 ≤ mass := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hleft (n : WaveVector) (hn : n ∉ low) : left n = 0 := if_neg hn
    have hdual (n : WaveVector) (hn : n ∉ low) : dual n = 0 := by funext i; simp only [dual, if_neg hn, Pi.zero_apply]
    have hsplit :=
      periodicSectionInputAnalysisSum_eq_sum_sourceKernel S low low left dual hleft hdual F F v w hw hw₁
    have hfirst (y : WaveVector × Fin 3) :
        (∑ z ∈ Q, left z.1 z.2 * kernel (z, y)) = H (x, y) := by
      refine (Finset.sum_product low indices (fun z => left z.1 z.2 * kernel (z, y))).trans ?_
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show (∑ j ∈ indices, left k j * kernel ((k, j), y)) =
        left k x.2 * kernel ((k, x.2), y) from ?_]
      · simp only [left, if_pos hk, Pi.single_eq_same]
        exact mul_comm _ _
      · refine Finset.sum_eq_single_of_mem x.2 (Finset.mem_univ _) fun j hj hne => ?_
        simp [left, hk, Pi.single_eq_of_ne hne]
    have hpair : periodicDyadicConvectionAnalysisSum S ![F left, F dual, v] w = (mass : ℂ) := by
      rw [hsplit]
      calc
        (∑ z ∈ Q.product Q, left z.1.1 z.1.2 * dual z.2.1 z.2.2 * kernel z) =
            ∑ z ∈ Q, ∑ y ∈ Q, left z.1 z.2 * dual y.1 y.2 * kernel (z, y) :=
          Finset.sum_product Q Q (fun z => left z.1.1 z.1.2 * dual z.2.1 z.2.2 * kernel z)
        _ =
            ∑ y ∈ Q, dual y.1 y.2 * ∑ z ∈ Q, left z.1 z.2 * kernel (z, y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z hz => by ring
        _ = ∑ y ∈ Q, ((‖row y‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [hfirst y]
          simp only [dual, if_pos (Finset.mem_product.mp hy).1]
          calc
            _ = row y * (starRingEnd ℂ) (row y) := by dsimp only [row]; ring
            _ = _ := by rw [Complex.mul_conj, Complex.sq_norm]
        _ = _ := by simp only [mass, Complex.ofReal_sum]
    have hleftPower :
        power left ≤ (4 : ℝ) * (modes.card : ℝ) * (M ^ 2 * (frequencyMagnitude x.1 * W)) ^ 2 := by
      unfold power
      rw [← Finset.sum_subset hE (fun n _ hn => by simp [hleft n hn])]
      have hle (n : WaveVector) (hn : n ∈ low) :
          ∑ j : Fin 3, (frequencyMagnitude n ^ 2 * ‖left n j‖) ^ 2 ≤
            (4 : ℝ) * (M ^ 2 * (frequencyMagnitude x.1 * W)) ^ 2 := by
        have hcomp (j : Fin 3) : ‖left n j‖ ≤ frequencyMagnitude x.1 * W := by
          exact ((norm_le_pi_norm _ j).trans_eq (by simp [left, hn, Pi.norm_single])).trans (hmoment x.1 hx n)
        calc
          _ ≤ ∑ _ : Fin 3, (M ^ 2 * (frequencyMagnitude x.1 * W)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) ?_ 2
            exact mul_le_mul (pow_le_pow_left₀ (frequencyMagnitude_nonneg n) (hlow n hn).2 2)
              (hcomp j) (norm_nonneg _) (sq_nonneg _)
          _ ≤ _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 4) (sq_nonneg _)
      calc
        _ ≤ ∑ _ ∈ low, (4 : ℝ) * (M ^ 2 * (frequencyMagnitude x.1 * W)) ^ 2 :=
          Finset.sum_le_sum hle
        _ = (4 : ℝ) * (low.card : ℝ) * (M ^ 2 * (frequencyMagnitude x.1 * W)) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by norm_num)) (sq_nonneg _)
    have hdualPower : power dual ≤ M ^ 2 * mass := by
      unfold power
      rw [← Finset.sum_subset hE (fun n _ hn => by simp [hdual n hn])]
      calc
        _ ≤ ∑ n ∈ low, ∑ j ∈ indices, M ^ 2 * ‖row (n, j)‖ ^ 2 := by
          refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun j _ => ?_
          have hω := hfreq n (hlow n hn).1
          have hnle : frequencyMagnitude n ≤ M := (hlow n hn).2
          simp only [dual, if_pos hn, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω]
          rw [show frequencyMagnitude n ^ 2 * (‖row (n, j)‖ / frequencyMagnitude n) =
            frequencyMagnitude n * ‖row (n, j)‖ by field_simp [hω.ne'], mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hω.le hnle 2) (sq_nonneg _)
        _ = ∑ y ∈ Q, M ^ 2 * ‖row y‖ ^ 2 := (Finset.sum_product low indices (fun y => M ^ 2 * ‖row y‖ ^ 2)).symm
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hleftRoot := Real.sqrt_le_sqrt hleftPower
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * (modes.card : ℝ)), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      Real.sqrt_sq (by positivity : 0 ≤ M ^ 2 * (frequencyMagnitude x.1 * W))] at hleftRoot
    have hdualRoot := Real.sqrt_le_sqrt hdualPower
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm] at hdualRoot
    have hestimate := hconv S E hE₀ left dual v w hw₁ V hV hv
    rw [hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmass] at hestimate
    have hmassBound : mass ≤ (bound * frequencyMagnitude x.1) * Real.sqrt mass := by
      refine hestimate.trans ?_
      calc
        _ ≤ C * (Real.sqrt 4 * Real.sqrt (modes.card : ℝ) *
            (M ^ 2 * (frequencyMagnitude x.1 * W))) * (M * Real.sqrt mass) * V :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hleftRoot hC) hdualRoot (Real.sqrt_nonneg _)
              (by positivity)) hV
        _ = _ := by dsimp only [bound]; norm_num; ring
    by_cases hzero : mass = 0
    · change Real.sqrt mass ≤ _
      rw [hzero, Real.sqrt_zero]
      exact mul_nonneg hbound (frequencyMagnitude_nonneg _)
    · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (lt_of_le_of_ne hmass (Ne.symm hzero)))
      rw [Real.mul_self_sqrt hmass]
      exact hmassBound
  have hzero (z : PeriodicSourceIndex) (hz : z ∈ P.product Q) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₀, hz₁⟩ := Finset.mem_product.mp hz
    exact ⟨(mem_annularCutoffModes.mp (Finset.mem_product.mp hz₀).1).1, (hlow _ (Finset.mem_product.mp hz₁).1).1⟩
  change ‖finitePeriodicSourceTest 1 (P.product Q) H‖ ≤ 500 * (1 + C) * M ^ 6 * W * V
  have hsource : ‖finitePeriodicSourceTest 1 (P.product Q) H‖ ≤ 2 * Real.sqrt (modes.card : ℝ) * bound := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sq_finitePeriodicSourceTest zero_lt_one _ hzero, one_pow, one_mul]
    have hsum (x : WaveVector × Fin 3) (hx : x ∈ P) :
        (∑ y ∈ Q, ‖H (x, y)‖ ^ 2 / (frequencyMagnitude x.1 ^ 2 * frequencyMagnitude y.1 ^ 2)) ≤
          bound ^ 2 := by
      have hx₀ := (mem_annularCutoffModes.mp (Finset.mem_product.mp hx).1).1
      have hω := hfreq x.1 hx₀
      rw [show (∑ y ∈ Q, ‖H (x, y)‖ ^ 2 / (frequencyMagnitude x.1 ^ 2 * frequencyMagnitude y.1 ^ 2)) =
        (∑ y ∈ Q, ‖H (x, y) / (frequencyMagnitude y.1 : ℂ)‖ ^ 2) / frequencyMagnitude x.1 ^ 2 from ?_]
      · apply (div_le_iff₀ (sq_pos_of_pos hω)).mpr
        have hrowSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrow x (Finset.mem_product.mp hx).1) 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hrowSq
        calc
          _ ≤ (bound * frequencyMagnitude x.1) ^ 2 := hrowSq
          _ = _ := by ring
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hfreq y.1 (hlow y.1 (Finset.mem_product.mp hy).1).1),
          div_pow, div_div, mul_comm (frequencyMagnitude y.1 ^ 2)]
    calc
      _ = ∑ x ∈ P, ∑ y ∈ Q, ‖H (x, y)‖ ^ 2 / (frequencyMagnitude x.1 ^ 2 * frequencyMagnitude y.1 ^ 2) :=
        Finset.sum_product P Q (fun z => ‖H z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2))
      _ ≤ ∑ _ ∈ P, bound ^ 2 := Finset.sum_le_sum hsum
      _ = (3 : ℝ) * (modes.card : ℝ) * bound ^ 2 := by
        have hcard : P.card = modes.card * 3 :=
          (Finset.card_product modes indices).trans (by simp [indices])
        rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_mul, Nat.cast_ofNat]
        ring
      _ ≤ _ := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        nlinarith only [mul_nonneg (Nat.cast_nonneg modes.card : (0 : ℝ) ≤ modes.card) (sq_nonneg bound)]
  calc
    _ ≤ 2 * Real.sqrt (modes.card : ℝ) * bound := hsource
    _ = 4 * C * M ^ 3 * (modes.card : ℝ) * W * V := by
      dsimp only [bound]
      rw [show 2 * Real.sqrt (modes.card : ℝ) * (2 * C * M ^ 3 * Real.sqrt (modes.card : ℝ) * W * V) =
        4 * C * M ^ 3 * Real.sqrt (modes.card : ℝ) ^ 2 * W * V by ring,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ 4 * C * M ^ 3 * (5 * M) ^ 3 * W * V := by
      gcongr
      exact annularCutoffModes_card_le hM
    _ ≤ _ := by
      rw [show 4 * C * M ^ 3 * (5 * M) ^ 3 * W * V = 500 * C * M ^ 6 * W * V by ring]
      gcongr
      linarith

/-- The quadratic Taylor factor contributes one more power of the floor. -/
theorem exists_norm_floorTaylorSourceTest_le_floor_power :
    ∃ C > (0 : ℝ), ∀ (M : ℝ), 1 ≤ M → ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
      (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity) (V : ℝ), 0 ≤ V →
      (∀ j, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁
        (fun n => if n ∈ retainedRegistryInputModes N E then c n else 0) j‖ ≤ V) →
      ∀ (R : ℝ) (center : Space) (χ : Space → ℝ), Continuous χ → (∀ x ∈ periodicCell 0, |χ x| ≤ 1) →
      (∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R) →
      ‖periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w c center χ‖ ≤
        C * M ^ 7 * (R ^ 2 * min 1 ((2 * |R|) ^ 3)) * V := by
  obtain ⟨C, hC, hsource⟩ := exists_norm_floorMomentSourceTest_le_floor_power
  refine ⟨9 * C, by positivity, ?_⟩
  intro M hM S N E hE₀ a ha ha₁ w hw hw₁ c V hV hv R center χ hχ hb hcore
  let size := R ^ 2 * min 1 ((2 * |R|) ^ 3)
  have hsize : 0 ≤ size := by dsimp only [size]; positivity
  have hm := zero_le_one.trans hM
  refine (hsource M hM S N E hE₀ a ha ha₁ w hw hw₁ c V hV hv (periodicFloorTaylorMoment center χ)
    (9 * M * size) (by positivity) ?_).trans_eq (by dsimp only [size]; ring)
  intro n hn k
  have hfreq := frequencyMagnitude_nonneg n
  have hnM := (mem_annularCutoffModes.mp hn).2
  calc
    _ ≤ (3 * frequencyMagnitude n) ^ 2 * R ^ 2 *
        (volume : Measure Space).real (periodicCell 0 ∩ Metric.closedBall center R) :=
      norm_periodicFloorTaylorMoment_le hfreq center hχ n k le_rfl hb hcore
    _ ≤ (3 * frequencyMagnitude n) ^ 2 * size := by
      dsimp only [size]
      rw [mul_assoc]
      gcongr
      exact real_volume_taylor_core_le center R
    _ = (9 * frequencyMagnitude n * size) * frequencyMagnitude n := by ring
    _ ≤ (9 * M * size) * frequencyMagnitude n := by gcongr
    _ = _ := mul_comm _ _

/-- Dropping the volume improvement gives the radius-squared estimate on
    every chart. -/
theorem SolvesOn.exists_uniform_floorTaylorSourceTest_radius_sq_bound {T ν M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 0 ≤ M) (N : ℕ) :
    ∃ B > (0 : ℝ), ∀ R : ℝ, ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (center : Space) (χ : Space → ℝ), Continuous χ → (∀ x ∈ periodicCell 0, |χ x| ≤ 1) →
      (∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R) →
      ‖periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w (velocityFourierCoeff (fun x => u (x, t))) center χ‖ ≤ B * R ^ 2 := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_floorTaylorSourceTest_core_bound hν hM N
  refine ⟨B, hB, ?_⟩
  intro R t ht K S E hE₀ hK hS a ha ha₁ haK w hw center χ hχ hb hcore
  exact (htest R t ht K S E hE₀ hK hS a ha ha₁ haK w hw center χ hχ hb hcore).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)) hB.le)

/-- Choose a positive registry norm bound before the hull and chart. -/
theorem SolvesOn.exists_uniform_floorTaylorSourceTest_bound {T ν M R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 0 ≤ M) (N : ℕ) :
    ∃ B > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (center : Space) (χ : Space → ℝ), Continuous χ → (∀ x ∈ periodicCell 0, |χ x| ≤ 1) →
      (∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R) →
      ‖periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w (velocityFourierCoeff (fun x => u (x, t))) center χ‖ ≤ B := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_floorTaylorSourceTest_core_bound hν hM N
  let factor := if R = 0 then (1 : ℝ) else R ^ 2 * min 1 ((2 * |R|) ^ 3)
  have hfactor : 0 < factor := by
    dsimp only [factor]
    split_ifs with h
    · exact zero_lt_one
    · exact mul_pos (sq_pos_of_ne_zero h) (lt_min zero_lt_one (pow_pos (mul_pos (by norm_num) (abs_pos.mpr h)) _))
  refine ⟨B * factor, mul_pos hB hfactor, ?_⟩
  intro t ht K S E hE₀ hK hS a ha ha₁ haK w hw center χ hχ hb hcore
  have hR : R ^ 2 * min 1 ((2 * |R|) ^ 3) ≤ factor := by
    by_cases h : R = 0
    · simp [factor, h]
    · simp [factor, h]
  exact (htest R t ht K S E hE₀ hK hS a ha ha₁ haK w hw center χ hχ hb hcore).trans
    (mul_le_mul_of_nonneg_left hR hB.le)

set_option maxHeartbeats 950000 in
private theorem SolvesOn.floorMomentSourceTest_pairing_eq
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (φ : WaveVector → Space → ℂ)
    (g : Space → Space) (hg : Continuous g) (hφ : ∀ n, Continuous (φ n))
    (hmode : ∀ x i, (g x i : ℂ) = ∑ n ∈ annularCutoffModes M, velocityFourierCoeff (fun y => u (y, t)) n i * φ n x) :
    let f (x : Space) := u (x, t)
    let c := velocityFourierCoeff f
    let Ψ := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w c
    (⟪periodicFloorMomentSourceTest M S N E hE₀ a ha ha₁ w c (periodicFloorMoment φ),
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
      cellIntegral 0 (fun x => dotVelocity (Ψ x) (g x)) := by
  intro f c Ψ
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let P := (annularCutoffModes M).product (Finset.univ : Finset (Fin 3))
  let Q := low.product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let H := periodicSectionSourceKernel S F F v w
  let K (z : PeriodicSourceIndex) := ∑ k ∈ low, H ((k, z.1.2), z.2) * periodicFloorMoment φ z.1.1 k
  let R (n : WaveVector) (i : Fin 3) := ∑ z ∈ Q, c z.1 z.2 * H ((n, i), z)
  have hzero (z : PeriodicSourceIndex) (hz : z ∈ P.product Q) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₀, hz₁⟩ := Finset.mem_product.mp hz
    have hm := Finset.filter_subset _ _ (Finset.filter_subset _ _ (Finset.mem_product.mp hz₁).1)
    exact ⟨(mem_annularCutoffModes.mp (Finset.mem_product.mp hz₀).1).1, fun he => hE₀ (he ▸ hm)⟩
  have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by rwa [hclock]
  change (⟪finitePeriodicSourceTest 1 (P.product Q) K, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
    cellIntegral 0 (fun x => dotVelocity (realFourierPacket low R x) (g x))
  rw [hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' _ hzero _, hclock,
    cellIntegral_realFourierPacket_pair_modes (annularCutoffModes M) low c R g hg φ hφ hmode]
  change (∑ z ∈ P.product Q, c z.1.1 z.1.2 * c z.2.1 z.2.2 * K z).re =
    ∑ i : Fin 3, (∑ n ∈ annularCutoffModes M, c n i * ∑ k ∈ low, R k i * periodicFloorMoment φ n k).re
  calc
    _ = (∑ y ∈ P, ∑ z ∈ Q, c y.1 y.2 * c z.1 z.2 * K (y, z)).re :=
      congrArg Complex.re (Finset.sum_product P Q (fun z => c z.1.1 z.1.2 * c z.2.1 z.2.2 * K z))
    _ = (∑ n ∈ annularCutoffModes M, ∑ i : Fin 3, ∑ z ∈ Q, c n i * c z.1 z.2 * K ((n, i), z)).re :=
      congrArg Complex.re (Finset.sum_product _ _ (fun y => ∑ z ∈ Q, c y.1 y.2 * c z.1 z.2 * K (y, z)))
    _ = _ := by
      rw [← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := annularCutoffModes M)]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [K, R, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Q) (t := low)]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring

/-- The normalized two-input source pairs exactly with the physical
    Taylor work of the existing floor receiver. -/
theorem SolvesOn.floorTaylorSourceTest_pairing_eq_taylor
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (center : Space) (χ : Space → ℝ) (hχ : Continuous χ) :
    let f (x : Space) := u (x, t)
    let c := velocityFourierCoeff f
    let U := periodicLowFrequencyVelocity M f
    let Ψ := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w c
    (⟪periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w c center χ,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
      cellIntegral 0 (fun x => χ x * dotVelocity (Ψ x) (spatialAffineRemainder U center (x - center))) := by
  intro f c U Ψ
  let g₀ (x : Space) := spatialAffineRemainder U center (x - center)
  let φ (n : WaveVector) (x : Space) := (χ x : ℂ) * modeCharacterTaylorRemainder n center x
  have hg₀ : Continuous g₀ := by
    change Continuous (fun x => U (center + (x - center)) - U center - fderiv ℝ U center (x - center))
    simp only [add_sub_cancel]
    exact ((smooth_periodicLowFrequencyVelocity M f).continuous.sub continuous_const).sub
      ((fderiv ℝ U center).continuous.comp (continuous_id.sub continuous_const))
  have hφ (n : WaveVector) : Continuous (φ n) :=
    (Complex.continuous_ofReal.comp hχ).mul (continuous_modeCharacterTaylorRemainder n center)
  have hmode (x : Space) (i : Fin 3) : ((χ x • g₀ x) i : ℂ) = ∑ n ∈ annularCutoffModes M, c n i * φ n x := by
    change ((χ x * g₀ x i : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, periodicLowFrequencyVelocity_taylor_eq_sum (hu.smoothPeriodicSolenoidal_slice ht), Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by dsimp only [φ, c, f]; ring
  have hmoment : periodicFloorMoment φ = periodicFloorTaylorMoment center χ := by
    funext n k
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    dsimp only [φ]
    ring
  have hpair := hu.floorMomentSourceTest_pairing_eq ht M S N E hE₀ a ha ha₁ w φ
    (fun x => χ x • g₀ x) (hχ.smul hg₀) hφ hmode
  rw [hmoment] at hpair
  exact hpair.trans (congrArg (cellIntegral 0) (funext fun x => by
    simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring))

/-- The two chart contributions accompanying the core Taylor remainder. -/
inductive FloorChartContribution
  | affine
  | exterior

/-- The first low input after selecting the affine or exterior contribution. -/
noncomputable def FloorChartContribution.field (part : FloorChartContribution) (U : Space → Space)
    (center : Space) (χ : Space → ℝ) (x : Space) : Space :=
  match part with
  | .affine => χ x • fderiv ℝ U center (x - center)
  | .exterior => (1 - χ x) • (U x - U center)

private noncomputable def FloorChartContribution.character (part : FloorChartContribution)
    (center : Space) (χ : Space → ℝ) (n : WaveVector) (x : Space) : ℂ :=
  match part with
  | .affine => (χ x : ℂ) * (modeCharacter n center * modePhase n (x - center))
  | .exterior => (1 - (χ x : ℂ)) * (modeCharacter n x - modeCharacter n center)

private theorem FloorChartContribution.continuous_field (part : FloorChartContribution)
    {U : Space → Space} (hU : Continuous U) (center : Space) {χ : Space → ℝ} (hχ : Continuous χ) :
    Continuous (part.field U center χ) := by
  cases part
  · exact hχ.smul ((fderiv ℝ U center).continuous.comp (continuous_id.sub continuous_const))
  · exact (continuous_const.sub hχ).smul (hU.sub continuous_const)

private theorem FloorChartContribution.continuous_character (part : FloorChartContribution)
    (center : Space) {χ : Space → ℝ} (hχ : Continuous χ) (n : WaveVector) :
    Continuous (part.character center χ n) := by
  have hc := Complex.continuous_ofReal.comp hχ
  cases part
  · exact hc.mul (continuous_const.mul ((modePhase n).continuous.comp (continuous_id.sub continuous_const)))
  · exact (continuous_const.sub hc).mul ((smooth_modeCharacter n).continuous.sub continuous_const)

private theorem FloorChartContribution.field_eq_sum (part : FloorChartContribution)
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) (M : ℝ)
    (center : Space) (χ : Space → ℝ) (x : Space) (i : Fin 3) :
    (part.field (periodicLowFrequencyVelocity M u) center χ x i : ℂ) =
      ∑ n ∈ annularCutoffModes M, velocityFourierCoeff u n i * part.character center χ n x := by
  cases part
  · simp only [field, character, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      ofReal_fderiv_periodicLowFrequencyVelocity_apply hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  · simp only [field, character, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Pi.sub_apply, ofReal_periodicLowFrequencyVelocity_apply hu,
      scalarPolynomial, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring

/-- The affine and exterior contributions use the same two input slots
    and the same retained receiver as the Taylor contribution. -/
noncomputable def periodicFloorChartSourceTest (part : FloorChartContribution)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity)
    (center : Space) (χ : Space → ℝ) : PhysicalPeriodicSource :=
  periodicFloorMomentSourceTest M S N E hE₀ a ha ha₁ w c (periodicFloorMoment (part.character center χ))

private theorem floorCharacter_pair_integral (k n : WaveVector) :
    (∫ x in periodicCell 0, modeCharacter (-k) x * modeCharacter n x) = if k = n then 1 else 0 := by
  let c (i : WaveVector) : ℂ := if i = n then 1 else 0
  have hc : Summable (fun i => ‖c i‖) :=
    summable_of_ne_finset_zero (s := {n}) (fun i hi => by simp [c, Finset.notMem_singleton.mp hi])
  have hseries : scalarFourierSeries c = modeCharacter n := by
    funext x
    unfold scalarFourierSeries
    rw [tsum_eq_single n]
    · simp [c]
    · intro i hi
      simp [c, hi]
  have h := periodicFourierCoeff_scalarFourierSeries hc k
  rw [hseries, periodicFourierCoeff_eq_unitCell (modeCharacter_periodic n)] at h
  simpa only [periodicCell, zero_add, unitCell, smul_eq_mul, c] using h

private theorem sum_floorChartMoments_eq_delta (center : Space) {χ : Space → ℝ} (hχ : Continuous χ)
    (n k : WaveVector) (hk : k ≠ 0) :
    periodicFloorMoment (FloorChartContribution.affine.character center χ) n k +
      periodicFloorTaylorMoment center χ n k + periodicFloorMoment (FloorChartContribution.exterior.character center χ) n k =
      if k = n then 1 else 0 := by
  let μ := volume.restrict (periodicCell (0 : Space))
  let ga (x : Space) := modeCharacter (-k) x * FloorChartContribution.affine.character center χ n x
  let gt (x : Space) := (χ x : ℂ) * modeCharacter (-k) x * modeCharacterTaylorRemainder n center x
  let ge (x : Space) := modeCharacter (-k) x * FloorChartContribution.exterior.character center χ n x
  have hmode : Continuous (modeCharacter (-k)) := (smooth_modeCharacter (-k)).continuous
  have hga : Integrable ga μ :=
    (hmode.mul (FloorChartContribution.affine.continuous_character center hχ n)).continuousOn.integrableOn_compact isCompact_Icc
  have hgt : Integrable gt μ := periodicFloorTaylorMoment_integrable center hχ n k
  have hge : Integrable ge μ :=
    (hmode.mul (FloorChartContribution.exterior.continuous_character center hχ n)).continuousOn.integrableOn_compact isCompact_Icc
  have hsum : (fun x => (ga x + gt x) + ge x) =
      fun x => modeCharacter (-k) x * modeCharacter n x - modeCharacter n center * modeCharacter (-k) x := by
    funext x
    dsimp only [ga, gt, ge, FloorChartContribution.character, modeCharacterTaylorRemainder]
    ring
  have hconst : (∫ x, modeCharacter (-k) x ∂μ) = 0 := by
    have hzero (x : Space) : modeCharacter 0 x = 1 := by simp [modeCharacter, modePhase_apply]
    simpa only [μ, hzero, mul_one, if_neg hk] using floorCharacter_pair_integral k 0
  change (∫ x, ga x ∂μ) + (∫ x, gt x ∂μ) + (∫ x, ge x ∂μ) = _
  rw [← integral_add hga hgt]
  change (∫ x, (ga + gt) x ∂μ) + (∫ x, ge x ∂μ) = _
  rw [← integral_add (hga.add hgt) hge]
  change (∫ x, ga x + gt x + ge x ∂μ) = _
  rw [hsum]
  have hpair : Integrable (fun x => modeCharacter (-k) x * modeCharacter n x) μ :=
    (hmode.mul (smooth_modeCharacter n).continuous).continuousOn.integrableOn_compact isCompact_Icc
  have hcenter : Integrable (fun x => modeCharacter n center * modeCharacter (-k) x) μ :=
    (continuous_const.mul hmode).continuousOn.integrableOn_compact isCompact_Icc
  have hzero : (∫ x, modeCharacter n center * modeCharacter (-k) x ∂μ) = 0 :=
    (integral_const_mul (μ := μ) (modeCharacter n center) (modeCharacter (-k))).trans
      ((congrArg (modeCharacter n center * ·) hconst).trans (mul_zero _))
  calc
    _ = (∫ x, modeCharacter (-k) x * modeCharacter n x ∂μ) -
      (∫ x, modeCharacter n center * modeCharacter (-k) x ∂μ) := integral_sub hpair hcenter
    _ = (∫ x, modeCharacter (-k) x * modeCharacter n x ∂μ) :=
      (congrArg ((∫ x, modeCharacter (-k) x * modeCharacter n x ∂μ) - ·) hzero).trans (sub_zero _)
    _ = _ := floorCharacter_pair_integral k n

private theorem finitePeriodicSourceTest_one_add_kernel (J : Finset PeriodicSourceIndex)
    (H H' : PeriodicSourceIndex → ℂ) :
    finitePeriodicSourceTest 1 J (fun z => H z + H' z) = finitePeriodicSourceTest 1 J H + finitePeriodicSourceTest 1 J H' := by
  simp only [finitePeriodicSourceTest_one_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  let weight := (frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ)
  change ((starRingEnd ℂ) (H z + H' z) / weight) • physicalPeriodicSourceBasis z =
    ((starRingEnd ℂ) (H z) / weight) • physicalPeriodicSourceBasis z +
      ((starRingEnd ℂ) (H' z) / weight) • physicalPeriodicSourceBasis z
  rw [map_add, add_div, add_smul]

set_option maxHeartbeats 1350000 in
/-- The sum of the chart tests is the exact two-low Fourier source test.
    The constant velocity vanishes against each nonzero receiver mode. -/
theorem periodicFloorLowLowSourceTest_eq_chartSources
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity)
    (center : Space) (χ : Space → ℝ) (hχ : Continuous χ) :
    periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w c =
      periodicFloorChartSourceTest .affine M S N E hE₀ a ha ha₁ w c center χ +
        periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w c center χ +
        periodicFloorChartSourceTest .exterior M S N E hE₀ a ha ha₁ w c center χ := by
  classical
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let indices := (Finset.univ : Finset (Fin 3))
  let P := (annularCutoffModes M).product indices
  let Q := low.product indices
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let H := periodicSectionSourceKernel S F F v w
  let K (moment : WaveVector → WaveVector → ℂ) (z : PeriodicSourceIndex) :=
    ∑ k ∈ low, H ((k, z.1.2), z.2) * moment z.1.1 k
  let mₐ := periodicFloorMoment (FloorChartContribution.affine.character center χ)
  let mₜ := periodicFloorTaylorMoment center χ
  let mₑ := periodicFloorMoment (FloorChartContribution.exterior.character center χ)
  let δ (n k : WaveVector) : ℂ := if k = n then 1 else 0
  have hlow₀ (k : WaveVector) (hk : k ∈ low) : k ≠ 0 := fun h =>
    hE₀ (h ▸ Finset.filter_subset _ _ (Finset.filter_subset _ _ hk))
  have hQ : Q ⊆ P := by
    intro z hz
    obtain ⟨hn, hi⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr ⟨mem_annularCutoffModes.mpr ⟨hlow₀ z.1 hn, (Finset.mem_filter.mp hn).2⟩, hi⟩
  have hdelta (z : PeriodicSourceIndex) :
      K δ z = if z.1.1 ∈ low then H z else 0 := by
    by_cases h : z.1.1 ∈ low
    · rw [if_pos h]
      refine (Finset.sum_eq_single_of_mem z.1.1 h (fun k _ hk => by simp [δ, hk])).trans ?_
      simp [δ]
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun k hk => by simp [δ, show k ≠ z.1.1 from fun he => h (he ▸ hk)]
  have hsum (z : PeriodicSourceIndex) : K mₐ z + K mₜ z + K mₑ z = K δ z := by
    simp only [K, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun k hk => congrArg (H ((k, z.1.2), z.2) * ·)
      (sum_floorChartMoments_eq_delta center hχ z.1.1 k (hlow₀ k hk))
  change finitePeriodicSourceTest 1 (Q.product Q) H =
    finitePeriodicSourceTest 1 (P.product Q) (K mₐ) + finitePeriodicSourceTest 1 (P.product Q) (K mₜ) +
      finitePeriodicSourceTest 1 (P.product Q) (K mₑ)
  rw [← finitePeriodicSourceTest_one_add_kernel, ← finitePeriodicSourceTest_one_add_kernel,
    funext hsum]
  simp only [finitePeriodicSourceTest_one_eq_sum]
  let term (k : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) : PhysicalPeriodicSource :=
    ((starRingEnd ℂ) (k z) / ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) • physicalPeriodicSourceBasis z
  change ∑ z ∈ Q.product Q, term H z = ∑ z ∈ P.product Q, term (K δ) z
  have hsubset : Q.product Q ⊆ P.product Q := Finset.product_subset_product hQ (fun _ h => h)
  rw [← Finset.sum_subset hsubset (f := term (K δ))]
  · exact Finset.sum_congr rfl fun z hz => by
      dsimp only [term]
      rw [hdelta, if_pos (Finset.mem_product.mp (Finset.mem_product.mp hz).1).1]
  · intro z hz hz'
    have hn : z.1.1 ∉ low := fun hn => hz' (Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hn, Finset.mem_univ _⟩, (Finset.mem_product.mp hz).2⟩)
    simp [term, hdelta, hn]

theorem periodicFloorChartSourceTest_repr_eq_zero_of_notMem (part : FloorChartContribution)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) (center : Space) (χ : Space → ℝ)
    (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs (annularCutoffModes M)) :
    physicalPeriodicSourceBasis.repr (periodicFloorChartSourceTest part M S N E hE₀ a ha ha₁ w c center χ) z = 0 :=
  periodicFloorMomentSourceTest_repr_eq_zero_of_notMem M S N E hE₀ a ha ha₁ w c
    (periodicFloorMoment (part.character center χ)) z hz

theorem continuousOn_periodicFloorChartSourceTest {I : Set ℝ} (part : FloorChartContribution)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hcont : ∀ n, ContinuousOn (fun t => c t n) I) (center : ℝ → Space) (hc : ContinuousOn center I)
    (χ : ℝ × Space → ℝ) (hχ : ContinuousOn χ (I ×ˢ univ)) :
    ContinuousOn (fun t => periodicFloorChartSourceTest part M S N E hE₀ a ha ha₁ w (c t)
      (center t) (fun x => χ (t, x))) I := by
  apply continuousOn_periodicFloorMomentSourceTest M S N E hE₀ a ha ha₁ w hw hw₁ c hcont
  intro n k
  apply continuousOn_periodicFloorMoment n k
  let J := I ×ˢ (univ : Set Space)
  have hcenter : ContinuousOn (fun z : ℝ × Space => center z.1) J :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hχ' : ContinuousOn (fun z => (χ z : ℂ)) J := Complex.continuous_ofReal.comp_continuousOn hχ
  have hchar := (smooth_modeCharacter n).continuous.comp_continuousOn hcenter
  cases part
  · exact hχ'.mul (hchar.mul ((modePhase n).continuous.comp_continuousOn
      (continuous_snd.continuousOn.sub hcenter)))
  · exact (continuousOn_const.sub hχ').mul
      (((smooth_modeCharacter n).continuous.comp continuous_snd).continuousOn.sub hchar)

private theorem norm_floorChart_modePhase_le (n : WaveVector) :
    ‖modePhase n‖ ≤ 3 * frequencyMagnitude n := by
  have hsize : waveSize n ≤ 3 * Real.sqrt (waveLengthSq n) := by
    calc
      _ ≤ ∑ _ : Fin 3, Real.sqrt (waveLengthSq n) := Finset.sum_le_sum fun i _ => wave_coordinate_le n i
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (2 * Real.pi) * waveSize n := norm_modePhase_le n
    _ ≤ (2 * Real.pi) * (3 * Real.sqrt (waveLengthSq n)) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by unfold frequencyMagnitude; ring

private theorem norm_floorAffineMoment_le {R : ℝ} (hR : 0 ≤ R) (n k : WaveVector) (center : Space)
    {χ : Space → ℝ} (hχ : Continuous χ) (hb : ∀ x ∈ periodicCell 0, |χ x| ≤ 1)
    (hcore : ∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R) :
    ‖periodicFloorMoment (FloorChartContribution.affine.character center χ) n k‖ ≤
      frequencyMagnitude n * (3 * R * min 1 ((2 * |R|) ^ 3)) := by
  let g (x : Space) := modeCharacter (-k) x * FloorChartContribution.affine.character center χ n x
  have hg : IntegrableOn g (periodicCell 0) :=
    ((smooth_modeCharacter (-k)).continuous.mul
      (FloorChartContribution.affine.continuous_character center hχ n)).continuousOn.integrableOn_compact isCompact_Icc
  let A := 3 * frequencyMagnitude n * R
  have hn := frequencyMagnitude_nonneg n
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hpoint (x : Space) (hx : x ∈ periodicCell 0) : ‖g x‖ ≤ A := by
    by_cases hz : χ x = 0
    · simpa [g, FloorChartContribution.character, hz] using hA
    simp only [g, FloorChartContribution.character, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_modeCharacter, one_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hb x hx)).trans (((modePhase n).le_opNorm _).trans ?_)
    exact mul_le_mul (norm_floorChart_modePhase_le n) (hcore x hx hz) (norm_nonneg _) (by positivity)
  have hzero (x : Space) (hx : x ∈ periodicCell 0) (hout : x ∉ Metric.closedBall center R) : g x = 0 := by
    have hχx : χ x = 0 := by
      by_contra h
      exact hout (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hcore x hx h)
    simp [g, FloorChartContribution.character, hχx]
  exact ((norm_cellIntegral_le_of_supported_on_ball hg hpoint hzero).trans
    (mul_le_mul_of_nonneg_left (real_volume_taylor_core_le center R) hA)).trans_eq (by dsimp only [A]; ring)

/-- The marked affine test gains one power of the chart radius from
    the linear factor and three from the volume of the core. -/
theorem exists_norm_floorAffineSourceTest_le_floor_power :
    ∃ C > (0 : ℝ), ∀ (M : ℝ), 1 ≤ M → ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
      (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity) (V : ℝ), 0 ≤ V →
      (∀ j, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁
        (fun n => if n ∈ retainedRegistryInputModes N E then c n else 0) j‖ ≤ V) →
      ∀ (R : ℝ), 0 ≤ R → ∀ (center : Space) (χ : Space → ℝ), Continuous χ →
      (∀ x ∈ periodicCell 0, |χ x| ≤ 1) → (∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R) →
      ‖periodicFloorChartSourceTest .affine M S N E hE₀ a ha ha₁ w c center χ‖ ≤ C * M ^ 6 * R ^ 4 * V := by
  obtain ⟨C, hC, hsource⟩ := exists_norm_floorMomentSourceTest_le_floor_power
  refine ⟨24 * C, by positivity, ?_⟩
  intro M hM S N E hE₀ a ha ha₁ w hw hw₁ c V hV hv R hR center χ hχ hb hcore
  let W := 3 * R * min 1 ((2 * |R|) ^ 3)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  calc
    _ ≤ C * M ^ 6 * W * V :=
      hsource M hM S N E hE₀ a ha ha₁ w hw hw₁ c V hV hv _ W hW
        (fun n _ k => norm_floorAffineMoment_le hR n k center hχ hb hcore)
    _ ≤ C * M ^ 6 * (3 * R * (2 * R) ^ 3) * V := by
      dsimp only [W]
      rw [abs_of_nonneg hR]
      gcongr
      exact min_le_right _ _
    _ = _ := by ring

private theorem norm_floorChartMoment_le (part : FloorChartContribution) {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (n k : WaveVector) (hn : frequencyMagnitude n ≤ M) (center : Space)
    {χ : Space → ℝ} (hχ : Continuous χ) (hb : ∀ x ∈ periodicCell 0, |χ x| ≤ 1)
    (hcore : ∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R) :
    ‖periodicFloorMoment (part.character center χ) n k‖ ≤ 4 + 3 * M * R := by
  let g (x : Space) := modeCharacter (-k) x * part.character center χ n x
  have hg : IntegrableOn g (periodicCell 0) :=
    ((smooth_modeCharacter (-k)).continuous.mul (part.continuous_character center hχ n)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hprod : 0 ≤ 3 * M * R := by positivity
  have hpoint (x : Space) (hx : x ∈ periodicCell 0) : ‖g x‖ ≤ 4 + 3 * M * R := by
    rw [show ‖g x‖ = ‖part.character center χ n x‖ by simp [g, norm_modeCharacter]]
    cases part
    · by_cases hz : χ x = 0
      · simpa [FloorChartContribution.character, hz] using (by positivity : 0 ≤ 4 + 3 * M * R)
      have hphase : ‖modePhase n‖ ≤ 3 * M := by
        exact (norm_floorChart_modePhase_le n).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
      simp only [FloorChartContribution.character, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_modeCharacter, one_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hb x hx)).trans ?_
      exact (((modePhase n).le_opNorm _).trans
        (mul_le_mul hphase (hcore x hx hz) (norm_nonneg _) (by positivity))).trans (le_add_of_nonneg_left (by norm_num))
    · simp only [FloorChartContribution.character, norm_mul]
      have hcut : ‖(1 : ℂ) - (χ x : ℂ)‖ ≤ 2 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_one]
        linarith only [hb x hx]
      have hmode : ‖modeCharacter n x - modeCharacter n center‖ ≤ 2 := by
        have h := norm_sub_le (modeCharacter n x) (modeCharacter n center)
        norm_num [norm_modeCharacter] at h
        exact h
      exact (mul_le_mul hcut hmode (norm_nonneg _) (by norm_num)).trans (by linarith only [hprod])
  change ‖∫ x in periodicCell 0, g x‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hg.norm (cell_integrable continuous_const 0)
    measurableSet_Icc hpoint).trans_eq ?_)
  rw [setIntegral_const, smul_eq_mul]
  simp [periodicCell, Measure.real, Real.volume_Icc_pi]

/-- A uniform finite-section bound for either chart contribution, before
    fixing the selected mask and selector. -/
theorem SolvesOn.exists_uniform_floorChartSourceTest_bound {T ν M R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 0 ≤ M) (hR : 0 ≤ R) (N : ℕ) :
    ∃ B > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (center : Space) (χ : Space → ℝ), Continuous χ → (∀ x ∈ periodicCell 0, |χ x| ≤ 1) →
      (∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R) → ∀ part,
      ‖periodicFloorChartSourceTest part M S N E hE₀ a ha ha₁ w
        (velocityFourierCoeff (fun x => u (x, t))) center χ‖ ≤ B := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_floorMomentSourceTest_bound (M := M) hν N
  refine ⟨B * (4 + 3 * M * R), by positivity, ?_⟩
  intro t ht K S E hE₀ hK hS a ha ha₁ haK w hw center χ hχ hb hcore part
  exact htest t ht K S E hE₀ hK hS a ha ha₁ haK w hw _ _ (by positivity) fun n hn k =>
    norm_floorChartMoment_le part hM hR n k (mem_annularCutoffModes.mp hn).2 center hχ hb hcore

/-- Transposition gives the signed physical work, including the original
    mask, selector, and Leray-projected receiver. -/
theorem SolvesOn.floorChartSourceTest_pairing_eq_work
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (part : FloorChartContribution)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (center : Space) (χ : Space → ℝ) (hχ : Continuous χ) :
    let f (x : Space) := u (x, t)
    let c := velocityFourierCoeff f
    let U := periodicLowFrequencyVelocity M f
    let Ψ := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w c
    (⟪periodicFloorChartSourceTest part M S N E hE₀ a ha ha₁ w c center χ,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
      cellIntegral 0 (fun x => dotVelocity (Ψ x) (part.field U center χ x)) := by
  intro f c U Ψ
  exact hu.floorMomentSourceTest_pairing_eq ht M S N E hE₀ a ha ha₁ w
    (part.character center χ) (part.field U center χ)
    (part.continuous_field (smooth_periodicLowFrequencyVelocity M f).continuous center hχ)
    (part.continuous_character center hχ) (part.field_eq_sum (hu.smoothPeriodicSolenoidal_slice ht) M center χ)

end NavierStokes
