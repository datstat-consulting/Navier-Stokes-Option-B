import PeriodicDyadicSchur
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Smooth periodic trace collars

At a fixed scale, embed the Fourier lattice isometrically in a Euclidean
frequency variable. Average the distance beyond the first collar against a
compactly supported smooth kernel in normalized phase coordinates.
-/

open MeasureTheory Set
open scoped ContDiff Convolution NNReal

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "FrequencySpace" => EuclideanSpace ℝ (Fin 3)
local notation "ExtendedPhase" => PacketTorus × FrequencySpace
local notation "NormalizedPhase" => Space × FrequencySpace

/-- Distance to a trace at a single spatial and frequency scale. -/
noncomputable def periodicPacketTraceDistance (R : ℝ) (Ω : Set PacketPoint)
    (z : PacketPoint) : ℝ :=
  sInf (periodicPacketDistance R z '' Ω)

private noncomputable def scaledFrequency (R : ℝ) (n : WaveVector) : FrequencySpace :=
  ((2 * Real.pi) / R) • WithLp.toLp 2 (fun j => (n j : ℝ))

private noncomputable def extendPhase (R : ℝ) (z : PacketPoint) : ExtendedPhase :=
  (z.1, scaledFrequency R z.2)

private theorem measurable_extendPhase (R : ℝ) : Measurable (extendPhase R) :=
  measurable_fst.prodMk ((measurable_of_countable (scaledFrequency R)).comp measurable_snd)

private noncomputable def extendedDistance (R : ℝ) (z w : ExtendedPhase) : ℝ :=
  R * ‖z.1 - w.1‖ + ‖z.2 - w.2‖

private theorem extendedDistance_extendPhase {R : ℝ} (hR : 0 < R) (z w : PacketPoint) :
    extendedDistance R (extendPhase R z) (extendPhase R w) = periodicPacketDistance R z w := by
  unfold extendedDistance extendPhase periodicPacketDistance
  congr 1
  unfold scaledFrequency frequencyMagnitude
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / R)]
  rw [show (WithLp.toLp 2 (fun j => (z.2 j : ℝ)) : FrequencySpace) -
      WithLp.toLp 2 (fun j => (w.2 j : ℝ)) =
      WithLp.toLp 2 (fun j => ((z.2 - w.2) j : ℝ)) by
    ext j
    simp [Pi.sub_apply, Int.cast_sub]]
  rw [EuclideanSpace.norm_eq, waveLengthSq]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

private theorem extendedDistance_nonneg {R : ℝ} (hR : 0 ≤ R) (z w : ExtendedPhase) :
    0 ≤ extendedDistance R z w :=
  add_nonneg (mul_nonneg hR (norm_nonneg _)) (norm_nonneg _)

private theorem extendedDistance_symm (R : ℝ) (z w : ExtendedPhase) :
    extendedDistance R z w = extendedDistance R w z := by
  simp [extendedDistance, norm_sub_rev]

private theorem extendedDistance_triangle {R : ℝ} (hR : 0 ≤ R) (z w v : ExtendedPhase) :
    extendedDistance R z v ≤ extendedDistance R z w + extendedDistance R w v := by
  have hs := dist_triangle z.1 w.1 v.1
  have hf := dist_triangle z.2 w.2 v.2
  simp only [dist_eq_norm] at hs hf
  unfold extendedDistance
  linarith only [mul_le_mul_of_nonneg_left hs hR, hf]

private theorem extendedDistance_le_norm {R : ℝ} (hR : 0 ≤ R) (z w : ExtendedPhase) :
    extendedDistance R z w ≤ (R + 1) * ‖z - w‖ := by
  change R * ‖(z - w).1‖ + ‖(z - w).2‖ ≤ (R + 1) * ‖z - w‖
  linarith only [mul_le_mul_of_nonneg_left (norm_fst_le (z - w)) hR, norm_snd_le (z - w)]

private noncomputable def extendedTraceDistance (R : ℝ) (Ω : Set ExtendedPhase)
    (z : ExtendedPhase) : ℝ :=
  sInf (extendedDistance R z '' Ω)

private theorem extendedTraceDistance_nonneg {R : ℝ} (hR : 0 ≤ R) (Ω : Set ExtendedPhase)
    (z : ExtendedPhase) : 0 ≤ extendedTraceDistance R Ω z :=
  Real.le_sInf (by rintro _ ⟨w, _, rfl⟩; exact extendedDistance_nonneg hR z w) le_rfl

private theorem extendedTraceDistance_le_add {R : ℝ} (hR : 0 ≤ R) {Ω : Set ExtendedPhase}
    (hΩ : Ω.Nonempty) (z w : ExtendedPhase) :
    extendedTraceDistance R Ω z ≤ extendedTraceDistance R Ω w + extendedDistance R z w := by
  have hb : BddBelow (extendedDistance R z '' Ω) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact extendedDistance_nonneg hR z v⟩
  apply sub_le_iff_le_add.mp
  apply le_csInf (hΩ.image _)
  rintro _ ⟨v, hv, rfl⟩
  exact sub_le_iff_le_add.mpr ((csInf_le hb ⟨v, hv, rfl⟩).trans
    ((extendedDistance_triangle hR z w v).trans_eq (add_comm _ _)))

private theorem extendedTraceDistance_abs_sub_le {R : ℝ} (hR : 0 ≤ R)
    {Ω : Set ExtendedPhase} (hΩ : Ω.Nonempty) (z w : ExtendedPhase) :
    |extendedTraceDistance R Ω z - extendedTraceDistance R Ω w| ≤ extendedDistance R z w := by
  rw [abs_sub_le_iff]
  constructor
  · linarith only [extendedTraceDistance_le_add hR hΩ z w]
  · rw [extendedDistance_symm]
    linarith only [extendedTraceDistance_le_add hR hΩ w z]

private theorem continuous_extendedTraceDistance {R : ℝ} (hR : 0 ≤ R)
    {Ω : Set ExtendedPhase} (hΩ : Ω.Nonempty) :
    Continuous (extendedTraceDistance R Ω) := by
  apply (show LipschitzWith ⟨R + 1, by positivity⟩ (extendedTraceDistance R Ω) from
    LipschitzWith.of_dist_le_mul ?_).continuous
  intro z w
  rw [Real.dist_eq, dist_eq_norm]
  exact (extendedTraceDistance_abs_sub_le hR hΩ z w).trans (extendedDistance_le_norm hR z w)

private theorem extendedTraceDistance_extendPhase {R : ℝ} (hR : 0 < R)
    (Ω : Set PacketPoint) (z : PacketPoint) :
    extendedTraceDistance R (extendPhase R '' Ω) (extendPhase R z) =
      periodicPacketTraceDistance R Ω z := by
  unfold extendedTraceDistance periodicPacketTraceDistance
  rw [Set.image_image]
  congr 1
  ext a
  simp only [Set.mem_image, extendedDistance_extendPhase hR]

theorem periodicPacketTraceDistance_measurable {R : ℝ} (hR : 0 < R)
    {Ω : Set PacketPoint} (hΩ : Ω.Nonempty) :
    Measurable (periodicPacketTraceDistance R Ω) := by
  have he : periodicPacketTraceDistance R Ω =
      extendedTraceDistance R (extendPhase R '' Ω) ∘ extendPhase R :=
    funext fun z => (extendedTraceDistance_extendPhase hR Ω z).symm
  rw [he]
  exact (continuous_extendedTraceDistance hR.le (hΩ.image _)).measurable.comp
    (measurable_extendPhase R)

theorem periodicPacketTraceDistance_eq_zero_of_mem {R : ℝ} (hR : 0 < R)
    {Ω : Set PacketPoint} {z : PacketPoint} (hz : z ∈ Ω) :
    periodicPacketTraceDistance R Ω z = 0 := by
  have hb : BddBelow (periodicPacketDistance R z '' Ω) :=
    ⟨0, by rintro _ ⟨w, _, rfl⟩; exact periodicPacketDistance_nonneg hR.le z w⟩
  apply le_antisymm
  · simpa [periodicPacketTraceDistance, periodicPacketDistance, frequencyMagnitude, waveLengthSq] using
      (csInf_le hb (mem_image_of_mem (periodicPacketDistance R z) hz))
  · rw [← extendedTraceDistance_extendPhase hR]
    exact extendedTraceDistance_nonneg hR.le _ _

private theorem torusPoint_sub_eq (x y : Space) :
    torusPoint (x - y) = torusPoint x - torusPoint y :=
  funext fun j => AddCircle.coe_sub 1 (x j) (y j)

private theorem norm_torusPoint_le (x : Space) : ‖torusPoint x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro j
  exact (QuotientAddGroup.norm_mk_le_norm (m := x j)).trans (norm_le_pi_norm x j)

private theorem continuous_torusPoint : Continuous torusPoint := by
  exact continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (continuous_apply j)

private noncomputable def shiftPhase (R : ℝ) (z : ExtendedPhase) (y : NormalizedPhase) :
    ExtendedPhase :=
  (z.1 - torusPoint (R⁻¹ • y.1), z.2 - y.2)

private theorem continuous_shiftPhase (R : ℝ) (z : ExtendedPhase) :
    Continuous (shiftPhase R z) := by
  exact (continuous_const.sub (continuous_torusPoint.comp
    (continuous_const.smul continuous_fst))).prodMk (continuous_const.sub continuous_snd)

private theorem extendedDistance_shift (R : ℝ) (z w : ExtendedPhase) (y : NormalizedPhase) :
    extendedDistance R (shiftPhase R z y) (shiftPhase R w y) = extendedDistance R z w := by
  simp only [extendedDistance, shiftPhase, sub_sub_sub_cancel_right]

private theorem extendedDistance_le_shift {R : ℝ} (hR : 0 < R)
    (z : ExtendedPhase) (y : NormalizedPhase) :
    extendedDistance R z (shiftPhase R z y) ≤ 2 * ‖y‖ := by
  simp only [extendedDistance, shiftPhase, sub_sub_cancel]
  calc
    _ ≤ R * ‖R⁻¹ • y.1‖ + ‖y.2‖ := by
      gcongr
      exact norm_torusPoint_le _
    _ = ‖y.1‖ + ‖y.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
        ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    _ ≤ _ := by linarith only [norm_fst_le y, norm_snd_le y]

private noncomputable def collarBump : ContDiffBump (0 : NormalizedPhase) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable abbrev collarMeasure : Measure NormalizedPhase :=
  Measure.addHaar

private noncomputable def collarKernel : NormalizedPhase → ℝ :=
  collarBump.normed collarMeasure

private noncomputable def collarIntegrand (R L : ℝ) (Ω : Set ExtendedPhase)
    (z : ExtendedPhase) (y : NormalizedPhase) : ℝ :=
  max 0 (extendedTraceDistance R Ω (shiftPhase R z (L • y)) - L)

private theorem integrable_collarIntegrand {R L : ℝ} (hR : 0 ≤ R)
    {Ω : Set ExtendedPhase} (hΩ : Ω.Nonempty) (z : ExtendedPhase) :
    Integrable (fun y => collarKernel y * collarIntegrand R L Ω z y) collarMeasure := by
  have h : Continuous (collarIntegrand R L Ω z) :=
    continuous_const.max (((continuous_extendedTraceDistance hR hΩ).comp
      ((continuous_shiftPhase R z).comp (continuous_const.smul continuous_id))).sub continuous_const)
  exact (collarBump.continuous_normed.mul h).integrable_of_hasCompactSupport
    (collarBump.hasCompactSupport_normed.mul_right)

private noncomputable def extendedCollar (R L : ℝ)
    (Ω : Set ExtendedPhase) (z : ExtendedPhase) : ℝ :=
  ∫ y, collarKernel y * collarIntegrand R L Ω z y ∂collarMeasure

/-- Smooth distance past the first collar, averaged in normalized coordinates
    and restricted to the Fourier lattice. -/
noncomputable def periodicTraceCollar (R : ℝ) {L : ℝ} (_hL : 0 < L)
    (Ω : Set PacketPoint) (z : PacketPoint) : ℝ :=
  extendedCollar R L (extendPhase R '' Ω) (extendPhase R z)

theorem periodicTraceCollar_nonneg {R L : ℝ} (hL : 0 < L)
    (Ω : Set PacketPoint) (z : PacketPoint) :
    0 ≤ periodicTraceCollar R hL Ω z :=
  integral_nonneg fun y => mul_nonneg (collarBump.nonneg_normed y) (le_max_left _ _)

private theorem integral_collarKernel_mul_const (c : ℝ) :
    (∫ y, collarKernel y * c ∂collarMeasure) = c := by
  rw [integral_mul_const]
  change (∫ y, collarBump.normed collarMeasure y ∂collarMeasure) * c = c
  rw [collarBump.integral_normed, one_mul]

private theorem collarKernel_shift_distance {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (z : ExtendedPhase) {y : NormalizedPhase} (hy : collarKernel y ≠ 0) :
    extendedDistance R z (shiftPhase R z (L • y)) ≤ L := by
  have hmem : y ∈ Function.support (collarBump.normed collarMeasure) := hy
  rw [collarBump.support_normed_eq] at hmem
  have hyNorm : ‖y‖ < 1 / 2 := by
    simpa [Metric.mem_ball, dist_zero_right, collarBump] using hmem
  refine (extendedDistance_le_shift hR z (L • y)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  linarith only [mul_le_mul_of_nonneg_left hyNorm.le hL.le]

/-- Collar smoothing loses at most two collar widths and preserves the upper
    bound by the unsmoothed distance. -/
theorem periodicTraceCollar_bounds {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {Ω : Set PacketPoint} (hΩ : Ω.Nonempty) (z : PacketPoint) :
    periodicPacketTraceDistance R Ω z - 2 * L ≤ periodicTraceCollar R hL Ω z ∧
      periodicTraceCollar R hL Ω z ≤ periodicPacketTraceDistance R Ω z := by
  let Ξ := extendPhase R '' Ω
  let v := extendPhase R z
  have hΞ : Ξ.Nonempty := hΩ.image _
  rw [← extendedTraceDistance_extendPhase hR Ω z]
  change extendedTraceDistance R Ξ v - 2 * L ≤ extendedCollar R L Ξ v ∧
    extendedCollar R L Ξ v ≤ extendedTraceDistance R Ξ v
  have hInt := integrable_collarIntegrand (L := L) hR.le hΞ v
  have hKernel := collarBump.integrable_normed (μ := collarMeasure)
  have hdist (y : NormalizedPhase) (hy : collarKernel y ≠ 0) :
      |extendedTraceDistance R Ξ v - extendedTraceDistance R Ξ (shiftPhase R v (L • y))| ≤ L :=
    (extendedTraceDistance_abs_sub_le hR.le hΞ _ _).trans (collarKernel_shift_distance hR hL _ hy)
  constructor
  · rw [← integral_collarKernel_mul_const (extendedTraceDistance R Ξ v - 2 * L)]
    refine integral_mono (hKernel.mul_const _) hInt fun y => ?_
    by_cases hy : collarKernel y = 0
    · simp [hy]
    apply mul_le_mul_of_nonneg_left _ (collarBump.nonneg_normed y)
    exact (show extendedTraceDistance R Ξ v - 2 * L ≤
      extendedTraceDistance R Ξ (shiftPhase R v (L • y)) - L by
      linarith only [(abs_sub_le_iff.mp (hdist y hy)).1]).trans (le_max_right _ _)
  · rw [← integral_collarKernel_mul_const (extendedTraceDistance R Ξ v)]
    refine integral_mono hInt (hKernel.mul_const _) fun y => ?_
    by_cases hy : collarKernel y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left (max_le (extendedTraceDistance_nonneg hR.le Ξ v) ?_)
      (collarBump.nonneg_normed y)
    linarith only [(abs_sub_le_iff.mp (hdist y hy)).2]

theorem periodicTraceCollar_eq_zero_of_mem {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {Ω : Set PacketPoint} {z : PacketPoint} (hz : z ∈ Ω) :
    periodicTraceCollar R hL Ω z = 0 := by
  exact le_antisymm ((periodicTraceCollar_bounds hR hL ⟨z, hz⟩ z).2.trans_eq
    (periodicPacketTraceDistance_eq_zero_of_mem hR hz)) (periodicTraceCollar_nonneg hL Ω z)

private theorem extendedCollar_le_add {R L : ℝ} (hR : 0 ≤ R)
    {Ω : Set ExtendedPhase} (hΩ : Ω.Nonempty) (z w : ExtendedPhase) :
    extendedCollar R L Ω z ≤ extendedCollar R L Ω w + extendedDistance R z w := by
  have hConst : Integrable (fun y => collarKernel y * extendedDistance R z w) collarMeasure :=
    collarBump.integrable_normed.mul_const _
  unfold extendedCollar
  rw [← integral_collarKernel_mul_const (extendedDistance R z w),
    ← integral_add (integrable_collarIntegrand hR hΩ w) hConst]
  refine integral_mono (integrable_collarIntegrand hR hΩ z)
    ((integrable_collarIntegrand hR hΩ w).add hConst) fun y => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (collarBump.nonneg_normed y)
  apply max_le
  · exact add_nonneg (le_max_left _ _) (extendedDistance_nonneg hR z w)
  · have hshift := extendedTraceDistance_le_add hR hΩ (shiftPhase R z (L • y)) (shiftPhase R w (L • y))
    rw [extendedDistance_shift] at hshift
    exact (show extendedTraceDistance R Ω (shiftPhase R z (L • y)) - L ≤
        extendedTraceDistance R Ω (shiftPhase R w (L • y)) - L + extendedDistance R z w by
      linarith only [hshift]).trans (add_le_add_left (le_max_right _ _) _)

private theorem extendedCollar_abs_sub_le {R L : ℝ} (hR : 0 ≤ R)
    {Ω : Set ExtendedPhase} (hΩ : Ω.Nonempty) (z w : ExtendedPhase) :
    |extendedCollar R L Ω z - extendedCollar R L Ω w| ≤ extendedDistance R z w := by
  rw [abs_sub_le_iff]
  constructor
  · linarith only [extendedCollar_le_add (L := L) hR hΩ z w]
  · rw [extendedDistance_symm]
    linarith only [extendedCollar_le_add (L := L) hR hΩ w z]

theorem periodicTraceCollar_abs_sub_le {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {Ω : Set PacketPoint} (hΩ : Ω.Nonempty) (z w : PacketPoint) :
    |periodicTraceCollar R hL Ω z - periodicTraceCollar R hL Ω w| ≤
      periodicPacketDistance R z w := by
  rw [← extendedDistance_extendPhase hR]
  exact extendedCollar_abs_sub_le hR.le (hΩ.image _) _ _

theorem periodicTraceCollar_measurable {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {Ω : Set PacketPoint} (hΩ : Ω.Nonempty) : Measurable (periodicTraceCollar R hL Ω) := by
  have hLip : LipschitzWith ⟨R + 1, by positivity⟩ (extendedCollar R L (extendPhase R '' Ω)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq, dist_eq_norm]
    exact (extendedCollar_abs_sub_le (L := L) hR.le (hΩ.image _) z w).trans
      (extendedDistance_le_norm hR.le z w)
  exact hLip.continuous.measurable.comp (measurable_extendPhase R)

private noncomputable def collarNormalizedPhase (R L : ℝ) (v : NormalizedPhase) :
    ExtendedPhase :=
  (torusPoint ((R⁻¹ * L) • v.1), L • v.2)

private theorem collarNormalizedPhase_sub (R L : ℝ) (v y : NormalizedPhase) :
    collarNormalizedPhase R L (v - y) = shiftPhase R (collarNormalizedPhase R L v) (L • y) := by
  simp [collarNormalizedPhase, shiftPhase, smul_sub, torusPoint_sub_eq, smul_smul]

private noncomputable def collarInput (R L : ℝ) (Ξ : Set ExtendedPhase) (v : NormalizedPhase) : ℝ :=
  max 0 (extendedTraceDistance R Ξ (collarNormalizedPhase R L v) - L)

private theorem continuous_collarInput {R L : ℝ} (hR : 0 ≤ R) {Ξ : Set ExtendedPhase}
    (hΞ : Ξ.Nonempty) : Continuous (collarInput R L Ξ) :=
  continuous_const.max (((continuous_extendedTraceDistance hR hΞ).comp
    ((continuous_torusPoint.comp (continuous_const.smul continuous_fst)).prodMk
      (continuous_const.smul continuous_snd))).sub continuous_const)

private theorem lipschitz_collarInput {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {Ξ : Set ExtendedPhase} (hΞ : Ξ.Nonempty) :
    LipschitzWith ⟨2 * L, by positivity⟩ (collarInput R L Ξ) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [Real.dist_eq, dist_eq_norm]
  change |max 0 (extendedTraceDistance R Ξ (collarNormalizedPhase R L v) - L) -
    max 0 (extendedTraceDistance R Ξ (collarNormalizedPhase R L w) - L)| ≤ 2 * L * ‖v - w‖
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  refine (extendedTraceDistance_abs_sub_le hR.le hΞ _ _).trans ?_
  have h := extendedDistance_le_shift hR (collarNormalizedPhase R L v) (L • (v - w))
  rw [← collarNormalizedPhase_sub, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hL] at h
  simpa [mul_assoc] using h

private theorem extendedCollar_normalized (R L : ℝ) (Ξ : Set ExtendedPhase) (v : NormalizedPhase) :
    extendedCollar R L Ξ (collarNormalizedPhase R L v) =
      (collarKernel ⋆[ContinuousLinearMap.mul ℝ ℝ, collarMeasure] collarInput R L Ξ) v := by
  simp only [extendedCollar, convolution_def, collarInput, collarIntegrand,
    collarNormalizedPhase_sub, ContinuousLinearMap.mul_apply']

private theorem continuous_collarKernel_iteratedFDeriv (m : ℕ) :
    Continuous (iteratedFDeriv ℝ m collarKernel) := by
  have hK : ContDiff ℝ ∞ collarKernel := collarBump.contDiff_normed
  exact hK.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)

set_option maxHeartbeats 600000 in
private theorem iteratedFDeriv_collarConvolution_apply (f : NormalizedPhase → ℝ)
    (hf : Continuous f) (m : ℕ) (x : NormalizedPhase) (v : Fin m → NormalizedPhase) :
    iteratedFDeriv ℝ m
        (collarKernel ⋆[ContinuousLinearMap.mul ℝ ℝ, collarMeasure] f) x v =
      ∫ y, iteratedFDeriv ℝ m collarKernel y v * f (x - y) ∂collarMeasure := by
  let mul := ContinuousLinearMap.mul ℝ ℝ
  have hK : ContDiff ℝ ∞ collarKernel := collarBump.contDiff_normed
  have hF : ContDiff ℝ ∞ (collarKernel ⋆[mul, collarMeasure] f) :=
    HasCompactSupport.contDiff_convolution_left mul collarBump.hasCompactSupport_normed hK
      hf.locallyIntegrable
  induction m generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply, convolution_def]
  | succ m ih =>
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => NormalizedPhase) ℝ (Fin.tail v)
    let k (y : NormalizedPhase) := ev (iteratedFDeriv ℝ m collarKernel y)
    have hkd : ContDiff ℝ 1 k :=
      ev.contDiff.comp (hK.iteratedFDeriv_right (by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact WithTop.coe_le_coe.mpr le_top))
    have hkc : HasCompactSupport k :=
      (collarBump.hasCompactSupport_normed.iteratedFDeriv m).comp_left ev.map_zero
    have hD (g : NormalizedPhase → ℝ) (hg : ContDiff ℝ ∞ g) (y : NormalizedPhase) :
        (iteratedFDeriv ℝ (m + 1) g y) v =
          fderiv ℝ (fun z => ev (iteratedFDeriv ℝ m g z)) y (v 0) := by
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) y :=
        hg.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m)) y
      rw [iteratedFDeriv_succ_apply_left]
      exact (congrArg (fun A : NormalizedPhase →L[ℝ] ℝ => A (v 0))
        (ev.hasFDerivAt.comp y hd.hasFDerivAt).fderiv).symm
    rw [hD _ hF]
    have he : (fun z => ev (iteratedFDeriv ℝ m (collarKernel ⋆[mul, collarMeasure] f) z)) =
        k ⋆[mul, collarMeasure] f := by
      funext z
      rw [convolution_def]
      exact ih z (Fin.tail v)
    rw [he, (hkc.hasFDerivAt_convolution_left mul hkd hf.locallyIntegrable x).fderiv, convolution_def]
    have hp (y : NormalizedPhase) :
        (ContinuousLinearMap.precompL NormalizedPhase mul (fderiv ℝ k y)) (f (x - y)) =
          f (x - y) • fderiv ℝ k y := by
      apply ContinuousLinearMap.ext
      intro w
      rw [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.smul_apply]
      exact mul_comm _ _
    simp only [hp]
    have hfshift : Continuous (fun y : NormalizedPhase => f (x - y)) :=
      hf.comp (continuous_const.sub continuous_id)
    have hInt : Integrable (fun y => f (x - y) • fderiv ℝ k y) collarMeasure := by
      change Integrable ((fun y => f (x - y)) • fderiv ℝ k) collarMeasure
      exact (hfshift.smul (hkd.continuous_fderiv (by norm_num))).integrable_of_hasCompactSupport
        ((hkc.fderiv ℝ).smul_left (f := fun y : NormalizedPhase => f (x - y)))
    rw [ContinuousLinearMap.integral_apply hInt]
    apply integral_congr_ae
    filter_upwards with y
    rw [hD _ hK]
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact mul_comm _ _

private theorem integrable_smul_collarKernel_iteratedFDeriv {g : NormalizedPhase → ℝ}
    (hg : Continuous g) (m : ℕ) :
    Integrable (fun y => g y • iteratedFDeriv ℝ m collarKernel y) collarMeasure := by
  change Integrable (g • iteratedFDeriv ℝ m collarKernel) collarMeasure
  exact (hg.smul (continuous_collarKernel_iteratedFDeriv m)).integrable_of_hasCompactSupport
    ((collarBump.hasCompactSupport_normed.iteratedFDeriv m).smul_left (f := g))

private theorem iteratedFDeriv_collarConvolution (f : NormalizedPhase → ℝ)
    (hf : Continuous f) (m : ℕ) (x : NormalizedPhase) :
    iteratedFDeriv ℝ m (collarKernel ⋆[ContinuousLinearMap.mul ℝ ℝ, collarMeasure] f) x =
      ∫ y, f (x - y) • iteratedFDeriv ℝ m collarKernel y ∂collarMeasure := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hfshift : Continuous (fun y : NormalizedPhase => f (x - y)) :=
    hf.comp (continuous_const.sub continuous_id)
  rw [ContinuousMultilinearMap.integral_apply (integrable_smul_collarKernel_iteratedFDeriv hfshift m)]
  simpa [mul_comm] using iteratedFDeriv_collarConvolution_apply f hf m x v

private noncomputable def collarKernelDerivativeMass (m : ℕ) : ℝ≥0 :=
  ⟨∫ y, ‖iteratedFDeriv ℝ m collarKernel y‖ ∂collarMeasure,
    integral_nonneg (fun _ => norm_nonneg _)⟩

private theorem lipschitz_iteratedFDeriv_collarConvolution {f : NormalizedPhase → ℝ}
    {c : ℝ≥0} (hf : LipschitzWith c f) (m : ℕ) :
    LipschitzWith (c * collarKernelDerivativeMass m)
      (iteratedFDeriv ℝ m (collarKernel ⋆[ContinuousLinearMap.mul ℝ ℝ, collarMeasure] f)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [dist_eq_norm, dist_eq_norm,
    iteratedFDeriv_collarConvolution f hf.continuous m x,
    iteratedFDeriv_collarConvolution f hf.continuous m z]
  have hInt (w : NormalizedPhase) :
      Integrable (fun y => f (w - y) • iteratedFDeriv ℝ m collarKernel y) collarMeasure :=
    integrable_smul_collarKernel_iteratedFDeriv (g := fun y => f (w - y))
      (hf.continuous.comp (continuous_const.sub continuous_id)) m
  have hx := hInt x
  have hz := hInt z
  rw [← integral_sub hx hz]
  have hK : Integrable (fun y => ‖iteratedFDeriv ℝ m collarKernel y‖) collarMeasure :=
    ((continuous_collarKernel_iteratedFDeriv m).integrable_of_hasCompactSupport
      (collarBump.hasCompactSupport_normed.iteratedFDeriv m)).norm
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y, ‖iteratedFDeriv ℝ m collarKernel y‖ * (c * ‖x - z‖) ∂collarMeasure := by
      refine integral_mono (hx.sub hz).norm (hK.mul_const _) fun y => ?_
      have h := hf.dist_le_mul (x - y) (z - y)
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at h
      simpa [← sub_smul, norm_smul, mul_comm] using
        mul_le_mul_of_nonneg_left h (norm_nonneg (iteratedFDeriv ℝ m collarKernel y))
    _ = _ := by
      rw [integral_mul_const, NNReal.coe_mul]
      change _ = (c : ℝ) * (∫ y, ‖iteratedFDeriv ℝ m collarKernel y‖ ∂collarMeasure) * ‖x - z‖
      ring

/-- The collar in coordinates normalized by the scale and the collar width.
    Its spatial and continuous frequency coordinates are both dimensionless. -/
noncomputable def periodicTraceCollarNormalized (R L : ℝ) (Ω : Set PacketPoint) :
    NormalizedPhase → ℝ :=
  collarKernel ⋆[ContinuousLinearMap.mul ℝ ℝ, collarMeasure] collarInput R L (extendPhase R '' Ω)

theorem periodicTraceCollarNormalized_contDiff {R L : ℝ} (hR : 0 < R)
    {Ω : Set PacketPoint} (hΩ : Ω.Nonempty) :
    ContDiff ℝ ∞ (periodicTraceCollarNormalized R L Ω) :=
  HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    collarBump.hasCompactSupport_normed collarBump.contDiff_normed
    (continuous_collarInput hR.le (hΩ.image _)).locallyIntegrable

/-- In normalized coordinates, every derivative is Lipschitz with constant
    bounded by the collar width times a constant depending only on the order. -/
theorem periodicTraceCollarNormalized_iteratedFDeriv_lipschitz (m : ℕ) :
    ∃ C : ℝ≥0, ∀ {R L : ℝ} (_ : 0 < R) (hL : 0 < L)
      {Ω : Set PacketPoint} (_ : Ω.Nonempty),
      LipschitzWith (C * ⟨L, hL.le⟩) (iteratedFDeriv ℝ m (periodicTraceCollarNormalized R L Ω)) := by
  refine ⟨2 * collarKernelDerivativeMass m, ?_⟩
  intro R L hR hL Ω hΩ
  have h := lipschitz_iteratedFDeriv_collarConvolution
    (lipschitz_collarInput hR hL (hΩ.image (extendPhase R))) m
  let c : ℝ≥0 := ⟨2 * L, by positivity⟩
  let r : ℝ≥0 := ⟨L, hL.le⟩
  change LipschitzWith (c * collarKernelDerivativeMass m)
    (iteratedFDeriv ℝ m (periodicTraceCollarNormalized R L Ω)) at h
  have he : c * collarKernelDerivativeMass m = 2 * collarKernelDerivativeMass m * r := by
    apply NNReal.eq
    change (2 * L) * ↑(collarKernelDerivativeMass m) =
      2 * ↑(collarKernelDerivativeMass m) * L
    ring
  rwa [he] at h

private theorem norm_iteratedFDeriv_succ_le_of_lipschitz
    {f : NormalizedPhase → ℝ} {m : ℕ} {C : ℝ≥0}
    (h : LipschitzWith C (iteratedFDeriv ℝ m f)) (x : NormalizedPhase) :
    ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤ (C : ℝ) := by
  rw [iteratedFDeriv_succ_eq_comp_left]
  exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ => NormalizedPhase) ℝ).symm.norm_map _).le.trans
    (norm_fderiv_le_of_lipschitz ℝ h)

/-- Every positive-order derivative of the normalized collar is bounded by
    its width uniformly in the trace, position, and dyadic scale. -/
theorem periodicTraceCollarNormalized_norm_iteratedFDeriv_succ_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {R L : ℝ} (_ : 0 < R) (_ : 0 < L)
      {Ω : Set PacketPoint} (_ : Ω.Nonempty) (v : NormalizedPhase),
      ‖iteratedFDeriv ℝ (m + 1) (periodicTraceCollarNormalized R L Ω) v‖ ≤ C * L := by
  obtain ⟨C, hC⟩ := periodicTraceCollarNormalized_iteratedFDeriv_lipschitz m
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro R L hR hL Ω hΩ v
  exact norm_iteratedFDeriv_succ_le_of_lipschitz (hC hR hL hΩ) v

private theorem hasFDerivAt_foldr_fwdDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : NormalizedPhase → E} {D : NormalizedPhase → NormalizedPhase →L[ℝ] E}
    (hf : ∀ x, HasFDerivAt f (D x) x) (ds : List NormalizedPhase) (x : NormalizedPhase) :
    HasFDerivAt (ds.foldr fwdDiff f) (ds.foldr fwdDiff D x) x := by
  induction ds generalizing x with
  | nil => exact hf x
  | cons d ds ih =>
    exact (((ih (x + d)).comp x ((hasFDerivAt_id x).add_const d)).sub (ih x)).congr_fderiv
      (by simp [fwdDiff])

private theorem map_foldr_fwdDiff {E F G : Type*} [AddCommGroup E] [AddCommGroup F]
    [AddCommMonoid G] (A : E →+ F) (f : G → E) (ds : List G) (x : G) :
    A (ds.foldr fwdDiff f x) = ds.foldr fwdDiff (A ∘ f) x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp only [List.foldr_cons, fwdDiff, map_sub, ih]

private theorem norm_foldr_fwdDiff_iteratedFDeriv_le {f : NormalizedPhase → ℝ}
    (hf : ContDiff ℝ ∞ f) (ds : List NormalizedPhase) (m : ℕ) (B : ℝ≥0)
    (hB : ∀ x, ‖iteratedFDeriv ℝ (m + ds.length) f x‖ ≤ B) (x : NormalizedPhase) :
    ‖ds.foldr fwdDiff (iteratedFDeriv ℝ m f) x‖ ≤
      ((B * (ds.map fun d => ‖d‖₊).prod : ℝ≥0) : ℝ) := by
  induction ds generalizing m x with
  | nil => simpa using hB x
  | cons d ds ih =>
    let F := ds.foldr fwdDiff (iteratedFDeriv ℝ m f)
    let B' := B * (ds.map fun e => ‖e‖₊).prod
    let A := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => NormalizedPhase) ℝ
    have hD : ∀ y, HasFDerivAt (iteratedFDeriv ℝ m f) (A (iteratedFDeriv ℝ (m + 1) f y)) y := by
      intro y
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, A.apply_symm_apply]
      exact (hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m)) y).hasFDerivAt
    have hF (y : NormalizedPhase) : HasFDerivAt F
        (ds.foldr fwdDiff (A ∘ iteratedFDeriv ℝ (m + 1) f) y) y :=
      hasFDerivAt_foldr_fwdDiff hD ds y
    have hLip : LipschitzWith B' F := by
      apply lipschitzWith_of_nnnorm_fderiv_le (fun y => (hF y).differentiableAt)
      intro y
      have he := map_foldr_fwdDiff A.toLinearEquiv.toAddMonoidHom
        (iteratedFDeriv ℝ (m + 1) f) ds y
      change A (ds.foldr fwdDiff (iteratedFDeriv ℝ (m + 1) f) y) =
        ds.foldr fwdDiff (A ∘ iteratedFDeriv ℝ (m + 1) f) y at he
      rw [(hF y).fderiv, ← he, ← NNReal.coe_le_coe, coe_nnnorm, A.norm_map]
      have hm : m + 1 + ds.length = m + (d :: ds).length := by simp; omega
      exact ih (m + 1) (by rw [hm]; exact hB) y
    have h := hLip.dist_le_mul (x + d) x
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h
    change ‖F (x + d) - F x‖ ≤ _
    refine h.trans_eq ?_
    simp only [B', List.map_cons, List.prod_cons, NNReal.coe_mul, coe_nnnorm]
    ring

/-- Each normalized frequency difference costs the norm of its increment.
    The estimate also allows increments in the spatial coordinates. -/
theorem periodicTraceCollarNormalized_norm_foldr_fwdDiff_iteratedFDeriv_le
    (m b : ℕ) (hm : 0 < m + b) :
    ∃ C ≥ (0 : ℝ), ∀ {R L : ℝ} (_ : 0 < R) (_ : 0 < L)
      {Ω : Set PacketPoint} (_ : Ω.Nonempty) (ds : List NormalizedPhase) (_ : ds.length = b)
      (v : NormalizedPhase),
      ‖ds.foldr fwdDiff (iteratedFDeriv ℝ m (periodicTraceCollarNormalized R L Ω)) v‖ ≤
        C * L * (ds.map fun d => ‖d‖).prod := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨C, hC, h⟩ := periodicTraceCollarNormalized_norm_iteratedFDeriv_succ_le n
  refine ⟨C, hC, ?_⟩
  intro R L hR hL Ω hΩ ds hds v
  let B : ℝ≥0 := ⟨C * L, mul_nonneg hC hL.le⟩
  have hB (x : NormalizedPhase) :
      ‖iteratedFDeriv ℝ (m + ds.length) (periodicTraceCollarNormalized R L Ω) x‖ ≤ B := by
    rw [hds, hn]
    exact h hR hL hΩ x
  refine (norm_foldr_fwdDiff_iteratedFDeriv_le (periodicTraceCollarNormalized_contDiff hR hΩ)
    ds m B hB v).trans_eq ?_
  rw [NNReal.coe_mul, NNReal.coe_list_prod]
  simp [B, List.map_map, Function.comp_def]

private noncomputable def collarNormalizedChart (R L : ℝ) (x : Space) (q : WaveVector) :
    NormalizedPhase :=
  ((R / L) • x, L⁻¹ • scaledFrequency R q)

private theorem periodicTraceCollar_eq_normalized {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (Ω : Set PacketPoint) (x : Space) (q : WaveVector) :
    periodicTraceCollar R hL Ω (torusPoint x, q) =
      periodicTraceCollarNormalized R L Ω (collarNormalizedChart R L x q) := by
  have hs : (R⁻¹ * L) * (R / L) = 1 := by field_simp
  rw [periodicTraceCollarNormalized, ← extendedCollar_normalized]
  simp [periodicTraceCollar, collarNormalizedPhase, collarNormalizedChart, extendPhase,
    smul_smul, hs, mul_inv_cancel₀ hL.ne']

private theorem iteratedFDeriv_periodicTraceCollar_apply {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) {Ω : Set PacketPoint} (hΩ : Ω.Nonempty)
    (m : ℕ) (x : Space) (q : WaveVector) (v : Fin m → Space) :
    iteratedFDeriv ℝ m (fun y => periodicTraceCollar R hL Ω (torusPoint y, q)) x v =
      iteratedFDeriv ℝ m (periodicTraceCollarNormalized R L Ω) (collarNormalizedChart R L x q)
        (fun i => ((R / L) • v i, 0)) := by
  let A := ((R / L) • ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] FrequencySpace)
  let z : NormalizedPhase := (0, L⁻¹ • scaledFrequency R q)
  let F := periodicTraceCollarNormalized R L Ω
  have hA (y : Space) : A y = ((R / L) • y, 0) := rfl
  have hchart (y : Space) : z + A y = collarNormalizedChart R L y q := by
    rw [hA]
    simp [z, collarNormalizedChart]
  have he : (fun y => periodicTraceCollar R hL Ω (torusPoint y, q)) =
      (fun u => F (z + u)) ∘ A := by
    funext y
    exact (periodicTraceCollar_eq_normalized hR hL Ω y q).trans (congrArg F (hchart y).symm)
  have hF : ContDiff ℝ ∞ (fun u => F (z + u)) :=
    (periodicTraceCollarNormalized_contDiff hR hΩ).comp (contDiff_const.add contDiff_id)
  rw [he, A.iteratedFDeriv_comp_right hF x (WithTop.coe_le_coe.mpr le_top),
    iteratedFDeriv_comp_add_left, hchart]
  rfl

private noncomputable def collarFrequencyStep (R L : ℝ) (d : WaveVector) : NormalizedPhase :=
  (0, L⁻¹ • scaledFrequency R d)

private theorem collarNormalizedChart_add (R L : ℝ) (x : Space) (q d : WaveVector) :
    collarNormalizedChart R L x (q + d) =
      collarNormalizedChart R L x q + collarFrequencyStep R L d := by
  have hf : scaledFrequency R (q + d) = scaledFrequency R q + scaledFrequency R d := by
    unfold scaledFrequency
    rw [← smul_add]
    congr 1
    ext i
    simp [Int.cast_add, Pi.add_apply]
  simp [collarNormalizedChart, collarFrequencyStep, hf, smul_add]

private theorem norm_collarFrequencyStep {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (d : WaveVector) :
    ‖collarFrequencyStep R L d‖ = frequencyMagnitude d / (R * L) := by
  have hnorm : ‖scaledFrequency R d‖ = frequencyMagnitude d / R := by
    unfold scaledFrequency frequencyMagnitude
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / R),
      EuclideanSpace.norm_eq, waveLengthSq]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  simp only [collarFrequencyStep, Prod.norm_def, norm_zero]
  rw [max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), hnorm]
  ring

private theorem foldr_fwdDiff_comp {E G V : Type*} [AddCommGroup E] [AddCommMonoid G]
    [AddCommMonoid V] (F : V → E) {g : G → V} {s : G → V}
    (h : ∀ q d, g (q + d) = g q + s d) (ds : List G) (q : G) :
    ds.foldr fwdDiff (F ∘ g) q = (ds.map s).foldr fwdDiff F (g q) := by
  induction ds generalizing q with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldr_cons, List.map_cons, fwdDiff, ih, h]

/-- Mixed spatial derivatives and lattice differences of the collar cost
    one factor `R / L` per derivative and one scaled frequency increment per
    difference. The constant depends only on the total order. -/
theorem periodicTraceCollar_norm_foldr_fwdDiff_iteratedFDeriv_le
    (m b : ℕ) (hm : 0 < m + b) :
    ∃ C ≥ (0 : ℝ), ∀ {R L : ℝ} (_ : 0 < R) (hL : 0 < L)
      {Ω : Set PacketPoint} (_ : Ω.Nonempty) (ds : List WaveVector) (_ : ds.length = b)
      (x : Space) (q : WaveVector),
      ‖ds.foldr fwdDiff (fun n =>
          iteratedFDeriv ℝ m (fun y => periodicTraceCollar R hL Ω (torusPoint y, n)) x) q‖ ≤
        C * L * (R / L) ^ m * (ds.map fun d => frequencyMagnitude d / (R * L)).prod := by
  obtain ⟨C, hC, h⟩ := periodicTraceCollarNormalized_norm_foldr_fwdDiff_iteratedFDeriv_le m b hm
  refine ⟨C, hC, ?_⟩
  intro R L hR hL Ω hΩ ds hds x q
  let f (n : WaveVector) :=
    iteratedFDeriv ℝ m (fun y => periodicTraceCollar R hL Ω (torusPoint y, n)) x
  let F := iteratedFDeriv ℝ m (periodicTraceCollarNormalized R L Ω)
  let g := collarNormalizedChart R L x
  let s := collarFrequencyStep R L
  let inc := (ds.map fun d => frequencyMagnitude d / (R * L)).prod
  have hinc : 0 ≤ inc := by
    apply List.prod_nonneg
    intro y hy
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
    exact div_nonneg (frequencyMagnitude_nonneg d) (mul_nonneg hR.le hL.le)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Space) ℝ v
  let w (i : Fin m) : NormalizedPhase := ((R / L) • v i, 0)
  let ew := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => NormalizedPhase) ℝ w
  have he : (ev ∘ f) = (ew ∘ F) ∘ g :=
    funext fun n => iteratedFDeriv_periodicTraceCollar_apply hR hL hΩ m x n v
  change ‖ev (ds.foldr fwdDiff f q)‖ ≤ C * L * (R / L) ^ m * inc * ∏ i, ‖v i‖
  have hev := map_foldr_fwdDiff ev.toAddMonoidHom f ds q
  have hew := map_foldr_fwdDiff ew.toAddMonoidHom F (ds.map s) (g q)
  change ev (ds.foldr fwdDiff f q) = ds.foldr fwdDiff (ev ∘ f) q at hev
  change ew ((ds.map s).foldr fwdDiff F (g q)) = (ds.map s).foldr fwdDiff (ew ∘ F) (g q) at hew
  have hcomp := foldr_fwdDiff_comp (ew ∘ F) (collarNormalizedChart_add R L x) ds q
  change ds.foldr fwdDiff ((ew ∘ F) ∘ g) q = (ds.map s).foldr fwdDiff (ew ∘ F) (g q) at hcomp
  rw [hev, he, hcomp, ← hew]
  have hnorm := h hR hL hΩ (ds.map s) (by simpa using hds) (g q)
  have hsteps : ((ds.map s).map fun d => ‖d‖).prod = inc := by
    simp [List.map_map, Function.comp_def, s, inc, norm_collarFrequencyStep hR hL]
  rw [hsteps] at hnorm
  have hw (i : Fin m) : ‖w i‖ = (R / L) * ‖v i‖ := by
    simp only [w, Prod.norm_def, norm_zero]
    rw [max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hL)]
  calc
    _ ≤ ‖(ds.map s).foldr fwdDiff F (g q)‖ * ∏ i, ‖w i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ C * L * inc * ∏ i, ‖w i‖ :=
      mul_le_mul_of_nonneg_right hnorm (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      simp only [hw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring

/-- The coordinate difference bound in the collar estimate, with the
    Fourier character factor absorbed into the constant. -/
theorem periodicTraceCollar_norm_coordinateDifferences_iteratedFDeriv_le
    (m b : ℕ) (hm : 0 < m + b) :
    ∃ C ≥ (0 : ℝ), ∀ {R L : ℝ} (_ : 0 < R) (hL : 0 < L)
      {Ω : Set PacketPoint} (_ : Ω.Nonempty) (js : List (Fin 3)) (_ : js.length = b)
      (x : Space) (q : WaveVector),
      ‖(js.map fun j => Pi.single j (1 : ℤ)).foldr fwdDiff (fun n =>
          iteratedFDeriv ℝ m (fun y => periodicTraceCollar R hL Ω (torusPoint y, n)) x) q‖ ≤
        C * L * (R / L) ^ m * (1 / (R * L)) ^ b := by
  obtain ⟨C, hC, h⟩ := periodicTraceCollar_norm_foldr_fwdDiff_iteratedFDeriv_le m b hm
  refine ⟨C * (2 * Real.pi) ^ b, mul_nonneg hC (by positivity), ?_⟩
  intro R L hR hL Ω hΩ js hjs x q
  have haj (j : Fin 3) : frequencyMagnitude (Pi.single j (1 : ℤ)) = 2 * Real.pi := by
    have hs : waveLengthSq (Pi.single j (1 : ℤ)) = 1 := by
      unfold waveLengthSq
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
    simp [frequencyMagnitude, hs]
  refine (h hR hL hΩ (js.map fun j => Pi.single j (1 : ℤ)) (by simpa using hjs) x q).trans_eq ?_
  have hp (is : List (Fin 3)) :
      (is.map fun _ => 2 * Real.pi / (R * L)).prod = (2 * Real.pi / (R * L)) ^ is.length := by
    induction is with
    | nil => simp
    | cons _ is ih => simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ']
  simp only [List.map_map, Function.comp_def, haj, hp, hjs, div_pow, one_pow]
  ring

theorem periodicTraceCollar_contDiff {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {Ω : Set PacketPoint} (hΩ : Ω.Nonempty) (q : WaveVector) :
    ContDiff ℝ ∞ (fun x : Space => periodicTraceCollar R hL Ω (torusPoint x, q)) := by
  simp_rw [periodicTraceCollar_eq_normalized hR hL]
  refine (periodicTraceCollarNormalized_contDiff hR hΩ).comp ?_
  exact (contDiff_id.const_smul (R / L)).prodMk contDiff_const

/-- The spatial derivative in each coordinate costs a single factor of the
    physical scale, uniformly over traces and collar widths. -/
theorem periodicTraceCollar_fderiv_basis_le {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {Ω : Set PacketPoint} (hΩ : Ω.Nonempty) (j : Fin 3) (q : WaveVector) (x : Space) :
    |fderiv ℝ (fun y : Space => periodicTraceCollar R hL Ω (torusPoint y, q)) x (basis j)| ≤ R := by
  let g (y : Space) := periodicTraceCollar R hL Ω (torusPoint y, q)
  have hg : LipschitzWith ⟨R, hR.le⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq, dist_eq_norm]
    refine (periodicTraceCollar_abs_sub_le hR hL hΩ (torusPoint y, q) (torusPoint z, q)).trans ?_
    simpa [periodicPacketDistance, ← torusPoint_sub_eq, frequencyMagnitude, waveLengthSq] using
      mul_le_mul_of_nonneg_left (norm_torusPoint_le (y - z)) hR.le
  have hb : ‖basis j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases h : i = j <;> simp [basis, Pi.single_apply, h]
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ g x‖ * ‖basis j‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ R * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hg) hb (norm_nonneg _) hR.le
    _ = R := mul_one R

private theorem periodicPacketDistance_at_adjacent_slice_le {z y : PeriodicFramePhase}
    (h : y.1 ≤ z.1 + 1) :
    periodicPacketDistance (periodicDyadicScale y.1) z.2 y.2 ≤
      2 * periodicDyadicPhaseDistance z y := by
  let k := min z.1 y.1
  have hlo : periodicDyadicScale k ≤ periodicDyadicScale y.1 :=
    periodicDyadicScale_mono (min_le_right _ _)
  have hhi : periodicDyadicScale y.1 ≤ 2 * periodicDyadicScale k := by
    have hky : y.1 ≤ k + 1 := by dsimp [k]; omega
    refine (periodicDyadicScale_mono hky).trans_eq ?_
    unfold periodicDyadicScale
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  have hx := mul_le_mul_of_nonneg_right hhi (norm_nonneg (z.2.1 - y.2.1))
  have hq := div_le_div_of_nonneg_left (frequencyMagnitude_nonneg (z.2.2 - y.2.2))
    (periodicDyadicScale_pos k) hlo
  have hq₀ := div_nonneg (frequencyMagnitude_nonneg (z.2.2 - y.2.2)) (periodicDyadicScale_pos k).le
  change periodicPacketDistance (periodicDyadicScale y.1) z.2 y.2 ≤
    2 * periodicPacketDistance (periodicDyadicScale k) z.2 y.2
  unfold periodicPacketDistance
  linarith only [hx, hq, hq₀]

private theorem periodicPacketDistance_paired (R : ℝ) (b : Bool) (z y : PacketPoint) :
    periodicPacketDistance R (z.1, if b then -z.2 else z.2) (y.1, if b then -y.2 else y.2) =
      periodicPacketDistance R z y := by
  cases b
  · rfl
  · change R * ‖z.1 - y.1‖ + frequencyMagnitude (-z.2 - -y.2) / R =
      R * ‖z.1 - y.1‖ + frequencyMagnitude (z.2 - y.2) / R
    rw [show -z.2 - -y.2 = -(z.2 - y.2) by abel, frequencyMagnitude_neg]

/-- A core distance bound at the target slice transfers to the entire
    adjacent-slice buffer, for either frequency label of a real packet. -/
theorem periodicTraceCollar_buffer_upper {L c : ℝ} (hL : 0 < L)
    {Ω : Set PacketPoint} (hΩ : Ω.Nonempty) {z y : PeriodicFramePhase}
    (hside : y.1 ≤ z.1 + 1) (hnear : periodicDyadicPhaseDistance z y < L) (b : Bool)
    (hcore : periodicPacketTraceDistance (periodicDyadicScale y.1) Ω
      (z.2.1, if b then -z.2.2 else z.2.2) ≤ c * L) :
    periodicTraceCollar (periodicDyadicScale y.1) hL Ω
      (y.2.1, if b then -y.2.2 else y.2.2) ≤ (c + 2) * L := by
  have hR := periodicDyadicScale_pos y.1
  have hv := abs_sub_le_iff.mp (periodicTraceCollar_abs_sub_le hR hL hΩ
    (z.2.1, if b then -z.2.2 else z.2.2) (y.2.1, if b then -y.2.2 else y.2.2))
  rw [periodicPacketDistance_paired] at hv
  have hu := (periodicTraceCollar_bounds hR hL hΩ (z.2.1, if b then -z.2.2 else z.2.2)).2
  linarith only [hv.2, hu, hcore, periodicPacketDistance_at_adjacent_slice_le hside, hnear]

/-- Four extra widths in the raw distance cover smoothing and the buffer
    across an adjacent scale. -/
theorem periodicTraceCollar_buffer_lower {L c : ℝ} (hL : 0 < L)
    {Ω : Set PacketPoint} (hΩ : Ω.Nonempty) {z y : PeriodicFramePhase}
    (hside : y.1 ≤ z.1 + 1) (hnear : periodicDyadicPhaseDistance z y < L) (b : Bool)
    (hext : (c + 4) * L ≤ periodicPacketTraceDistance (periodicDyadicScale y.1) Ω
      (z.2.1, if b then -z.2.2 else z.2.2)) :
    c ≤ periodicTraceCollar (periodicDyadicScale y.1) hL Ω
      (y.2.1, if b then -y.2.2 else y.2.2) / L := by
  apply (le_div_iff₀ hL).mpr
  have hR := periodicDyadicScale_pos y.1
  have hv := abs_sub_le_iff.mp (periodicTraceCollar_abs_sub_le hR hL hΩ
    (z.2.1, if b then -z.2.2 else z.2.2) (y.2.1, if b then -y.2.2 else y.2.2))
  rw [periodicPacketDistance_paired] at hv
  have hl := (periodicTraceCollar_bounds hR hL hΩ (z.2.1, if b then -z.2.2 else z.2.2)).1
  linarith only [hv.1, hl, hext, periodicPacketDistance_at_adjacent_slice_le hside, hnear]

end NavierStokes
