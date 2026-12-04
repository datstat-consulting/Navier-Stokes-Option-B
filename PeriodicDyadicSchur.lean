import PeriodicDyadicKernel

/-!
# Uniform Schur tails for the periodic dyadic frame

The normalized spatial and lattice volumes compensate each other. This
gives a uniform six-dimensional volume estimate on each scale slice.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

/-- Distance in a phase slice, with the spatial and frequency variables
    scaled reciprocally. The torus norm uses the shortest periodic displacement. -/
noncomputable def periodicPacketDistance (R : ℝ) (z w : PacketTorus × WaveVector) : ℝ :=
  R * ‖z.1 - w.1‖ + frequencyMagnitude (z.2 - w.2) / R

theorem periodicPacketDistance_nonneg {R : ℝ} (hR : 0 ≤ R) (z w : PacketTorus × WaveVector) :
    0 ≤ periodicPacketDistance R z w :=
  add_nonneg (mul_nonneg hR (norm_nonneg _)) (div_nonneg (frequencyMagnitude_nonneg _) hR)

theorem periodicPacketDistance_comm (R : ℝ) (z w : PacketTorus × WaveVector) :
    periodicPacketDistance R z w = periodicPacketDistance R w z := by
  unfold periodicPacketDistance
  rw [show w.1 - z.1 = -(z.1 - w.1) by abel, show w.2 - z.2 = -(z.2 - w.2) by abel,
    norm_neg, frequencyMagnitude_neg]

theorem measurable_periodicPacketDistance_right (R : ℝ) (z : PacketTorus × WaveVector) :
    Measurable (periodicPacketDistance R z) := by
  have hs : Measurable (fun y : PacketTorus => ‖z.1 - y‖) := (continuous_const.sub continuous_id).norm.measurable
  have hf : Measurable (fun n : WaveVector => frequencyMagnitude (z.2 - n)) := measurable_of_countable _
  exact (measurable_const.mul (hs.comp measurable_fst)).add ((hf.comp measurable_snd).div_const R)

/-- Phase displacement with independent scales for space and frequency. -/
noncomputable def periodicPacketMixedDistance (R S : ℝ) (z w : PacketTorus × WaveVector) : ℝ :=
  R * ‖z.1 - w.1‖ + frequencyMagnitude (z.2 - w.2) / S

theorem periodicPacketMixedDistance_nonneg {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (z w : PacketTorus × WaveVector) : 0 ≤ periodicPacketMixedDistance R S z w :=
  add_nonneg (mul_nonneg hR (norm_nonneg _)) (div_nonneg (frequencyMagnitude_nonneg _) hS)

theorem measurable_periodicPacketMixedDistance_right (R S : ℝ) (z : PacketTorus × WaveVector) :
    Measurable (periodicPacketMixedDistance R S z) := by
  have hs : Measurable (fun y : PacketTorus => ‖z.1 - y‖) := (continuous_const.sub continuous_id).norm.measurable
  have hf : Measurable (fun n : WaveVector => frequencyMagnitude (z.2 - n)) := measurable_of_countable _
  exact (measurable_const.mul (hs.comp measurable_fst)).add ((hf.comp measurable_snd).div_const S)

section HaarMeasure

attribute [local instance] instMeasureSpaceUnitAddCircle

private theorem unitAddCircleVolume_eq_volume :
    (volume : Measure UnitAddCircle) = @volume (AddCircle (1 : ℝ)) (AddCircle.measureSpace 1) := by
  change AddCircle.haarAddCircle = _
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  norm_num

local instance : IsFiniteMeasure (volume : Measure UnitAddCircle) := by
  rw [unitAddCircleVolume_eq_volume]
  infer_instance

private theorem unitAddCircle_volume_closedBall_le (x : UnitAddCircle) (a : ℝ) :
    (volume : Measure UnitAddCircle) (closedBall x a) ≤ ENNReal.ofReal (2 * a) := by
  rw [unitAddCircleVolume_eq_volume, AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

private theorem periodicTorusMeasure_closedBall_le (x : PacketTorus) {a : ℝ} (ha : 0 ≤ a) :
    periodicTorusMeasure (closedBall x a) ≤ ENNReal.ofReal ((2 * a) ^ 3) := by
  have hvol : periodicTorusMeasure (closedBall x a) =
      ∏ i : Fin 3, (volume : Measure UnitAddCircle) (closedBall (x i) a) := volume_pi_closedBall x ha
  rw [hvol, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * a)]
  calc
    _ ≤ ∏ _i : Fin 3, ENNReal.ofReal (2 * a) := Finset.prod_le_prod' fun i _ => unitAddCircle_volume_closedBall_le (x i) a
    _ = _ := by simp

end HaarMeasure

private theorem phaseFrequencyBox_card_le {R r : ℝ} (hR : 1 ≤ R) (hr : 1 ≤ r) :
    ((waveBox ⌈r * R / (2 * Real.pi)⌉₊).card : ℝ) ≤ (2 / (2 * Real.pi) + 3) ^ 3 * (r * R) ^ 3 := by
  let B := r * R / (2 * Real.pi)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hceil : (⌈B⌉₊ : ℝ) < B + 1 := Nat.ceil_lt_add_one (by dsimp only [B]; positivity)
  have hunit : 1 ≤ r * R := by simpa using mul_le_mul hr hR zero_le_one hr₀
  rw [waveBox_card_eq]
  push_cast
  calc
    _ ≤ ((2 / (2 * Real.pi) + 3) * (r * R)) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ 2 * B + 3 := by linarith only [hceil]
        _ = (2 / (2 * Real.pi)) * (r * R) + 3 := by dsimp only [B]; ring
        _ ≤ (2 / (2 * Real.pi)) * (r * R) + 3 * (r * R) := by linarith only [hunit]
        _ = _ := by ring
    _ = _ := by rw [mul_pow]

private noncomputable def periodicPhaseVolumeConstant : ℝ :=
    8 * (2 / (2 * Real.pi) + 3) ^ 3

private theorem periodicPhaseVolumeConstant_nonneg : 0 ≤ periodicPhaseVolumeConstant := by
  unfold periodicPhaseVolumeConstant
  positivity

/-- The Haar-times-counting volume of a mixed-scale phase ball grows with
    the cube of the frequency-to-space scale ratio. -/
theorem periodicPacketMeasure_mixed_sublevel_le (z : PacketTorus × WaveVector) {R S r : ℝ}
    (hR : 0 < R) (hS : 1 ≤ S) (hr : 1 ≤ r) :
    periodicPacketMeasure {w | periodicPacketMixedDistance R S z w ≤ r} ≤
      ENNReal.ofReal ((periodicPhaseVolumeConstant * (S / R) ^ 3) * r ^ 6) := by
  have hSp := zero_lt_one.trans_le hS
  have hr₀ := zero_le_one.trans hr
  let F := (waveBox ⌈r * S / (2 * Real.pi)⌉₊).image fun a => z.2 - a
  let U := closedBall z.1 (r / R)
  have hsub : {w | periodicPacketMixedDistance R S z w ≤ r} ⊆ U ×ˢ (↑F : Set WaveVector) := by
    intro w hw
    have hs : 0 ≤ R * ‖z.1 - w.1‖ := by positivity
    have hf : 0 ≤ frequencyMagnitude (z.2 - w.2) / S := div_nonneg (frequencyMagnitude_nonneg _) hSp.le
    change R * ‖z.1 - w.1‖ + frequencyMagnitude (z.2 - w.2) / S ≤ r at hw
    constructor
    · change dist w.1 z.1 ≤ r / R
      rw [dist_eq_norm, norm_sub_rev]
      exact (le_div_iff₀ hR).mpr (by nlinarith only [hw, hf])
    · change w.2 ∈ F
      apply Finset.mem_image.mpr
      refine ⟨z.2 - w.2, mem_waveBox.mpr (fun i => ?_), by abel⟩
      have hfreq : frequencyMagnitude (z.2 - w.2) ≤ r * S :=
        (div_le_iff₀ hSp).mp (by linarith only [hw, hs])
      have hsqrt : Real.sqrt (waveLengthSq (z.2 - w.2)) ≤ r * S / (2 * Real.pi) := by
        apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        simpa only [frequencyMagnitude, mul_comm] using hfreq
      exact (wave_coordinate_le _ i).trans (hsqrt.trans (Nat.le_ceil _))
  have hcount : (Measure.count : Measure WaveVector) F ≤
      ENNReal.ofReal ((2 / (2 * Real.pi) + 3) ^ 3 * (r * S) ^ 3) := by
    rw [Measure.count_apply_finset]
    have hc : ((F.card : ℕ) : ℝ) ≤ ((waveBox ⌈r * S / (2 * Real.pi)⌉₊).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hc.trans (phaseFrequencyBox_card_le hS hr))
  calc
    _ ≤ periodicPacketMeasure (U ×ˢ (↑F : Set WaveVector)) := measure_mono hsub
    _ = periodicTorusMeasure U * (Measure.count : Measure WaveVector) F := by
      change (periodicTorusMeasure.prod (Measure.count : Measure WaveVector)) _ = _
      exact Measure.prod_prod _ _
    _ ≤ ENNReal.ofReal ((2 * (r / R)) ^ 3) * ENNReal.ofReal ((2 / (2 * Real.pi) + 3) ^ 3 * (r * S) ^ 3) :=
      mul_le_mul' (periodicTorusMeasure_closedBall_le z.1 (div_nonneg hr₀ hR.le)) hcount
    _ = _ := by
      rw [← ENNReal.ofReal_mul (pow_nonneg (by positivity : 0 ≤ 2 * (r / R)) _)]
      congr 1
      unfold periodicPhaseVolumeConstant
      field_simp [hR.ne']
      ring

/-- The Haar-times-counting measure of a normalized phase ball grows like
    `r⁶`, with a constant independent of the scale at `R ≥ 1`. -/
theorem periodicPacketMeasure_sublevel_le (z : PacketTorus × WaveVector) {R r : ℝ}
    (hR : 1 ≤ R) (hr : 1 ≤ r) :
    periodicPacketMeasure {w | periodicPacketDistance R z w ≤ r} ≤
      ENNReal.ofReal (periodicPhaseVolumeConstant * r ^ 6) := by
  have hRp := zero_lt_one.trans_le hR
  simpa only [periodicPacketMixedDistance, periodicPacketDistance, div_self hRp.ne', one_pow, mul_one]
    using periodicPacketMeasure_mixed_sublevel_le z hRp hR hr

private noncomputable def radialSeries : ℝ := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2

private theorem radialSeries_summable : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff (f := fun j : ℕ => 1 / (j : ℝ) ^ 2) 1).mpr
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem radialSeries_nonneg : 0 ≤ radialSeries := tsum_nonneg fun _ => by positivity

private theorem lintegral_radial_inverse_pow_le_of_sublevels {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (d : X → ℝ) (hd : Measurable d) (hpos : ∀ x, 0 ≤ d x)
    {V : ℝ} (hV : 0 ≤ V) (hvol : ∀ r ≥ 1, μ {x | d x ≤ r} ≤ ENNReal.ofReal (V * r ^ 6)) :
    (∫⁻ x, ENNReal.ofReal (1 / (1 + d x) ^ 8) ∂μ) ≤ ENNReal.ofReal (V * radialSeries) := by
  let B (j : ℕ) := {x | d x ≤ (j : ℝ) + 1}
  let b (j : ℕ) := ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 8)
  let f (j : ℕ) := (B j).indicator (fun _ => b j)
  have hB (j : ℕ) : MeasurableSet (B j) := measurableSet_le hd measurable_const
  have hdom (x : X) : ENNReal.ofReal (1 / (1 + d x) ^ 8) ≤ ∑' j, f j x := by
    let j := ⌊d x⌋₊
    have hj : x ∈ B j := (Nat.lt_floor_add_one (d x)).le
    have hj' : (j : ℝ) ≤ d x := Nat.floor_le (hpos x)
    calc
      _ ≤ b j := by
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_left (by norm_num) (pow_pos (by positivity) _)
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hj']) _
      _ = f j x := (indicator_of_mem hj (fun _ : X => b j)).symm
      _ ≤ _ := ENNReal.le_tsum j
  have hrow (j : ℕ) : (∫⁻ x, f j x ∂μ) ≤ ENNReal.ofReal (V * (1 / ((j : ℝ) + 1) ^ 2)) := by
    have hpos' : 0 < (j : ℝ) + 1 := by positivity
    calc
      _ = b j * μ (B j) := lintegral_indicator_const (hB j) _
      _ ≤ b j * ENNReal.ofReal (V * ((j : ℝ) + 1) ^ 6) :=
        mul_le_mul_right (hvol ((j : ℝ) + 1) (le_add_of_nonneg_left (Nat.cast_nonneg j))) _
      _ = _ := by
        unfold b
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / ((j : ℝ) + 1) ^ 8)]
        congr 1
        field_simp [hpos'.ne']
  calc
    _ ≤ ∫⁻ x, ∑' j, f j x ∂μ := lintegral_mono hdom
    _ = ∑' j, ∫⁻ x, f j x ∂μ := lintegral_tsum fun j => (measurable_const.indicator (hB j)).aemeasurable
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (V * (1 / ((j : ℝ) + 1) ^ 2)) := ENNReal.tsum_le_tsum hrow
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (radialSeries_summable.mul_left V), tsum_mul_left]
      rfl

private theorem lintegral_radial_inverse_pow_tail_le_of_sublevels {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (d : X → ℝ) (hd : Measurable d) (hpos : ∀ x, 0 ≤ d x)
    {V C L : ℝ} (hV : 0 ≤ V) (hC : 0 ≤ C) (hL : 0 < L)
    (hvol : ∀ r ≥ 1, μ {x | d x ≤ r} ≤ ENNReal.ofReal (V * r ^ 6))
    {E : Set X} (hE : MeasurableSet E) (hsep : ∀ x ∈ E, L ≤ d x) (m : ℕ) :
    (∫⁻ x in E, ENNReal.ofReal (C / (1 + d x) ^ (m + 8)) ∂μ) ≤
      ENNReal.ofReal ((C * V * radialSeries) / L ^ m) := by
  let B := C / L ^ m
  let f (x : X) := ENNReal.ofReal (1 / (1 + d x) ^ 8)
  have hB : 0 ≤ B := div_nonneg hC (pow_nonneg hL.le _)
  have hf : Measurable f := by
    dsimp only [f]
    exact ENNReal.measurable_ofReal.comp (measurable_const.div ((measurable_const.add hd).pow_const _))
  have hdom (x : X) (hx : x ∈ E) : ENNReal.ofReal (C / (1 + d x) ^ (m + 8)) ≤ ENNReal.ofReal B * f x := by
    have hx' : 0 ≤ d x := hpos x
    change _ ≤ ENNReal.ofReal B * ENNReal.ofReal (1 / (1 + d x) ^ 8)
    rw [← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (C / (1 + d x) ^ m) * (1 / (1 + d x) ^ 8) := by rw [div_mul_div_comm, mul_one, pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hC (pow_pos hL _) (pow_le_pow_left₀ hL.le (by linarith [hsep x hx]) _))
        (by positivity)
  calc
    _ ≤ ∫⁻ x in E, ENNReal.ofReal B * f x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with x hx
      exact hdom x hx
    _ ≤ ∫⁻ x, ENNReal.ofReal B * f x ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal B * ∫⁻ x, f x ∂μ := lintegral_const_mul _ hf
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (V * radialSeries) :=
      mul_le_mul_right (lintegral_radial_inverse_pow_le_of_sublevels μ d hd hpos hV hvol) _
    _ = _ := by rw [← ENNReal.ofReal_mul hB]; congr 1; dsimp only [B]; ring

/-- Mixed-scale radial integrals and their tails. The scale ratio accounts
    for the volume of the modulation lattice at the chosen spatial width. -/
theorem lintegral_periodicPacketMixedDistance_inverse_pow (m : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ {R S : ℝ}, 0 < R → 1 ≤ S → ∀ z : PacketTorus × WaveVector,
      let d := periodicPacketMixedDistance R S z
      (∫⁻ w, ENNReal.ofReal (1 / (1 + d w) ^ 8) ∂periodicPacketMeasure) ≤
        ENNReal.ofReal (A * (S / R) ^ 3) ∧
      ∀ {L : ℝ}, 0 < L →
        (∫⁻ w in {w | L ≤ d w}, ENNReal.ofReal (1 / (1 + d w) ^ (m + 8)) ∂periodicPacketMeasure) ≤
          ENNReal.ofReal (A * (S / R) ^ 3 / L ^ m) := by
  refine ⟨periodicPhaseVolumeConstant * radialSeries,
    mul_nonneg periodicPhaseVolumeConstant_nonneg radialSeries_nonneg, ?_⟩
  intro R S hR hS z d
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hd : Measurable d := measurable_periodicPacketMixedDistance_right R S z
  have hpos (w : PacketTorus × WaveVector) : 0 ≤ d w :=
    periodicPacketMixedDistance_nonneg hR.le hS₀ z w
  have hV : 0 ≤ periodicPhaseVolumeConstant * (S / R) ^ 3 :=
    mul_nonneg periodicPhaseVolumeConstant_nonneg (pow_nonneg (div_nonneg hS₀ hR.le) _)
  have hvol (r : ℝ) (hr : 1 ≤ r) := periodicPacketMeasure_mixed_sublevel_le z hR hS hr
  refine ⟨?_, ?_⟩
  · have hh := lintegral_radial_inverse_pow_le_of_sublevels periodicPacketMeasure d hd hpos hV hvol
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  · intro L hL
    have hh := lintegral_radial_inverse_pow_tail_le_of_sublevels periodicPacketMeasure d hd hpos hV
      zero_le_one hL hvol (measurableSet_le measurable_const hd) (fun _ hw => hw) m
    simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using hh

/-- Uniform one-shell Schur integrals for the radial majorants used by both
    the packet reproducing kernel and the annular inverse kernels. -/
theorem lintegral_periodicPacketDistance_inverse_pow (m : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → ∀ z : PacketTorus × WaveVector,
      (∫⁻ w, ENNReal.ofReal (1 / (1 + periodicPacketDistance R z w) ^ 8) ∂periodicPacketMeasure) ≤
        ENNReal.ofReal A ∧
      ∀ {L : ℝ}, 0 < L →
        (∫⁻ w in {w | L ≤ periodicPacketDistance R z w},
          ENNReal.ofReal (1 / (1 + periodicPacketDistance R z w) ^ (m + 8)) ∂periodicPacketMeasure) ≤
          ENNReal.ofReal (A / L ^ m) := by
  let V := periodicPhaseVolumeConstant
  have hV : 0 ≤ V := periodicPhaseVolumeConstant_nonneg
  refine ⟨V * radialSeries, mul_nonneg hV radialSeries_nonneg, ?_⟩
  intro R hR z
  let d := periodicPacketDistance R z
  have hd : Measurable d := measurable_periodicPacketDistance_right _ _
  have hn : ∀ w, 0 ≤ d w := periodicPacketDistance_nonneg (zero_le_one.trans hR) z
  have hvol (r : ℝ) (hr : 1 ≤ r) : periodicPacketMeasure {w | d w ≤ r} ≤
      ENNReal.ofReal (V * r ^ 6) := periodicPacketMeasure_sublevel_le z hR hr
  refine ⟨lintegral_radial_inverse_pow_le_of_sublevels periodicPacketMeasure d hd hn hV hvol, ?_⟩
  intro L hL
  simpa only [one_mul] using lintegral_radial_inverse_pow_tail_le_of_sublevels periodicPacketMeasure d hd hn
    hV zero_le_one hL hvol (measurableSet_le measurable_const hd) (fun _ hw => hw) m

noncomputable def periodicDyadicGaussianKernel (z w : PeriodicFramePhase) : ℂ :=
  periodicMultiscaleKernel (fun k => periodicGaussianWindow (periodicDyadicScale k))
    periodicDyadicBandModes periodicDyadicBand z w

/-- On an overlapping pair of bands, use the smaller scale for the
    normalized phase distance. -/
noncomputable def periodicDyadicPhaseDistance (z w : PeriodicFramePhase) : ℝ :=
  periodicPacketDistance (periodicDyadicScale (min z.1 w.1)) z.2 w.2

theorem periodicDyadicPhaseDistance_comm (z w : PeriodicFramePhase) :
    periodicDyadicPhaseDistance z w = periodicDyadicPhaseDistance w z := by
  rw [periodicDyadicPhaseDistance, periodicDyadicPhaseDistance, min_comm, periodicPacketDistance_comm]

theorem measurable_periodicDyadicPhaseDistance_right (z : PeriodicFramePhase) :
    Measurable (periodicDyadicPhaseDistance z) :=
  measurable_from_prod_countable_right fun k =>
    measurable_periodicPacketDistance_right (periodicDyadicScale (min z.1 k)) z.2

theorem norm_periodicDyadicGaussianKernel_comm (z w : PeriodicFramePhase) :
    ‖periodicDyadicGaussianKernel z w‖ = ‖periodicDyadicGaussianKernel w z‖ := by
  unfold periodicDyadicGaussianKernel periodicMultiscaleKernel periodicPacketKernel
  rw [← inner_conj_symm (𝕜 := ℂ), Complex.norm_conj]

private theorem periodicDyadicGaussianKernel_zero_of_min_nonpos {z w : PeriodicFramePhase}
    (hk : min z.1 w.1 ≤ 0) : periodicDyadicGaussianKernel z w = 0 := by
  unfold periodicDyadicGaussianKernel periodicMultiscaleKernel
  rw [periodicPacketKernel_eq_sum]
  by_cases hzw : z.1 ≤ w.1
  · rw [min_eq_left hzw] at hk
    rw [periodicDyadicBandModes_eq_empty_of_nonpos hk, Finset.empty_inter, Finset.sum_empty]
  · rw [min_eq_right (le_of_not_ge hzw)] at hk
    rw [periodicDyadicBandModes_eq_empty_of_nonpos hk, Finset.inter_empty, Finset.sum_empty]

private theorem norm_periodicDyadicGaussianKernel_le_distance (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ z w : PeriodicFramePhase,
      ‖periodicDyadicGaussianKernel z w‖ ≤ C / (1 + periodicDyadicPhaseDistance z w) ^ N := by
  obtain ⟨C, hC, h⟩ := norm_periodicDyadicMultiscaleKernel_le_phase N
  refine ⟨C, hC, fun z w => ?_⟩
  let x := z.2.1 - w.2.1
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun j => ‖x j‖) Finset.univ_nonempty
  have hx : ‖x‖ = ‖x i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (x i))).mpr (fun j => hi j (Finset.mem_univ j))) (norm_le_pi_norm x i)
  have hb := h i z w
  dsimp only at hb
  rw [show ‖(z.2.1 - w.2.1) i‖ = ‖z.2.1 - w.2.1‖ from hx.symm] at hb
  simpa only [periodicDyadicPhaseDistance, periodicPacketDistance, periodicDyadicGaussianKernel, add_assoc] using hb

private theorem lintegral_periodicPhaseKernel_slice_tail_le (B : PeriodicFramePhase → PeriodicFramePhase → ℂ)
    (hsmall : ∀ z w, min z.1 w.1 ≤ 0 → B z w = 0) (m : ℕ)
    (hdecay : ∃ C ≥ (0 : ℝ), ∀ z w, ‖B z w‖ ≤ C / (1 + periodicDyadicPhaseDistance z w) ^ (m + 8)) :
    ∃ C ≥ (0 : ℝ), ∀ (z : PeriodicFramePhase) (k : ℤ) {L : ℝ}, 0 < L →
      (∫⁻ w : PacketTorus × WaveVector in {w | L ≤ periodicDyadicPhaseDistance z (k, w)},
        ‖B z (k, w)‖ₑ ∂periodicPacketMeasure) ≤ ENNReal.ofReal (C / L ^ m) := by
  obtain ⟨C, hC, hK⟩ := hdecay
  let V := periodicPhaseVolumeConstant
  have hV : 0 ≤ V := periodicPhaseVolumeConstant_nonneg
  have hS := radialSeries_nonneg
  refine ⟨C * V * radialSeries, by positivity, fun z k L hL => ?_⟩
  by_cases hmin : 0 ≤ min z.1 k
  · let R := periodicDyadicScale (min z.1 k)
    have hR : 1 ≤ R := by
      simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hmin
    let d := periodicPacketDistance R z.2
    change (∫⁻ w in {w | L ≤ d w}, ‖B z (k, w)‖ₑ ∂periodicPacketMeasure) ≤ _
    calc
      _ ≤ ∫⁻ w in {w | L ≤ d w}, ENNReal.ofReal (C / (1 + d w) ^ (m + 8)) ∂periodicPacketMeasure := by
        apply lintegral_mono
        intro w
        change ‖B z (k, w)‖ₑ ≤ ENNReal.ofReal (C / (1 + d w) ^ (m + 8))
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hK z (k, w))
      _ ≤ _ := lintegral_radial_inverse_pow_tail_le_of_sublevels periodicPacketMeasure d
        (measurable_periodicPacketDistance_right _ _) (periodicPacketDistance_nonneg (zero_le_one.trans hR) _)
        hV hC hL (fun _ hr => periodicPacketMeasure_sublevel_le z.2 hR hr)
        (measurableSet_le measurable_const (measurable_periodicPacketDistance_right _ _)) (fun _ hw => hw) m
  · have hz (w : PacketTorus × WaveVector) : B z (k, w) = 0 :=
      hsmall z (k, w) (le_of_not_ge hmin)
    simp only [hz, enorm_zero, lintegral_zero, zero_le]

private theorem lintegral_multiscale_le_of_three_slices (f : PeriodicFramePhase → ℝ≥0∞) (hf : Measurable f)
    (k₀ : ℤ) {A : ℝ≥0∞}
    (hbound : ∀ k : ℤ, (∫⁻ w, f (k, w) ∂periodicPacketMeasure) ≤ A)
    (hoff : ∀ k : ℤ, k + 2 ≤ k₀ ∨ k₀ + 2 ≤ k → ∀ w, f (k, w) = 0) :
    (∫⁻ w, f w ∂periodicMultiscaleMeasure) ≤ 3 * A := by
  let J (k : ℤ) := ∫⁻ w, f (k, w) ∂periodicPacketMeasure
  let S : Finset ℤ := {k₀ - 1, k₀, k₀ + 1}
  have hS : S.card = 3 := by
    have h₁ : k₀ - 1 ∉ ({k₀, k₀ + 1} : Finset ℤ) := by simp; omega
    have h₂ : k₀ ∉ ({k₀ + 1} : Finset ℤ) := by simp
    simp only [S, Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂, Finset.card_singleton]
  have hzero (k : ℤ) (hk : k ∉ S) : J k = 0 := by
    have hnot : k ≠ k₀ - 1 ∧ k ≠ k₀ ∧ k ≠ k₀ + 1 := by
      simpa only [S, Finset.mem_insert, Finset.mem_singleton, not_or] using hk
    have hgap : k + 2 ≤ k₀ ∨ k₀ + 2 ≤ k := by omega
    simp only [J, hoff k hgap, lintegral_zero]
  rw [periodicMultiscaleMeasure, lintegral_prod f hf.aemeasurable, lintegral_count]
  change (∑' k, J k) ≤ _
  rw [tsum_eq_sum hzero]
  calc
    _ ≤ ∑ _k ∈ S, A := Finset.sum_le_sum fun k _ => hbound k
    _ = _ := by simp [hS, nsmul_eq_mul]

private theorem lintegral_multiscale_restrict_le_of_three_slices (K : PeriodicFramePhase → ℝ≥0∞)
    (hK : Measurable K) {E : Set PeriodicFramePhase} (hE : MeasurableSet E) (k₀ : ℤ) {A : ℝ≥0∞}
    (hbound : ∀ k : ℤ, (∫⁻ w in {w | (k, w) ∈ E}, K (k, w) ∂periodicPacketMeasure) ≤ A)
    (hoff : ∀ k : ℤ, k + 2 ≤ k₀ ∨ k₀ + 2 ≤ k → ∀ w, K (k, w) = 0) :
    (∫⁻ w in E, K w ∂periodicMultiscaleMeasure) ≤ 3 * A := by
  rw [← lintegral_indicator hE K]
  apply lintegral_multiscale_le_of_three_slices (E.indicator K) (hK.indicator hE) k₀
  · intro k
    let Eₖ : Set (PacketTorus × WaveVector) := {w | (k, w) ∈ E}
    have hmk : Measurable (fun w : PacketTorus × WaveVector => (k, w)) := measurable_const.prodMk measurable_id
    have hEk : MeasurableSet Eₖ := hE.preimage hmk
    calc
      _ = ∫⁻ w in Eₖ, K (k, w) ∂periodicPacketMeasure := by
        rw [← lintegral_indicator hEk]
        apply lintegral_congr
        intro w
        by_cases hw : (k, w) ∈ E <;> simp [Eₖ, hw]
      _ ≤ _ := hbound k
  · intro k hk w
    by_cases hw : (k, w) ∈ E <;> simp [hw, hoff k hk w]

private theorem measurable_enorm_kernel_slice {X : Type*} [MeasurableSpace X] {K : X → X → ℂ}
    (hK : Measurable (Function.uncurry K)) (z : X) : Measurable (fun w : X => ‖K z w‖ₑ) := by
  have hp : Measurable (fun w : X => (z, w)) := measurable_const.prodMk measurable_id
  have hn : Measurable (fun v : ℂ => ‖v‖ₑ) := continuous_enorm.measurable
  exact hn.comp (hK.comp hp)

/-- Uniform absolute row mass from phase decay and the three overlapping
    dyadic scale slices. -/
theorem lintegral_periodicPhaseKernel_row_le (B : PeriodicFramePhase → PeriodicFramePhase → ℂ)
    (hB : Measurable (Function.uncurry B))
    (hsmall : ∀ z w, min z.1 w.1 ≤ 0 → B z w = 0)
    (hgap : ∀ z w, w.1 + 2 ≤ z.1 ∨ z.1 + 2 ≤ w.1 → B z w = 0)
    (hdecay : ∃ C ≥ (0 : ℝ), ∀ z w, ‖B z w‖ ≤ C / (1 + periodicDyadicPhaseDistance z w) ^ 8) :
    ∃ C ≥ (0 : ℝ), ∀ z : PeriodicFramePhase,
      (∫⁻ w, ‖B z w‖ₑ ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal C := by
  obtain ⟨D, hD, hkernel⟩ := hdecay
  obtain ⟨A, hA, hradial⟩ := lintegral_periodicPacketDistance_inverse_pow 0
  refine ⟨3 * (D * A), by positivity, fun z => ?_⟩
  calc
    _ ≤ (3 : ℝ≥0∞) * ENNReal.ofReal (D * A) := by
      apply lintegral_multiscale_le_of_three_slices _ (measurable_enorm_kernel_slice hB z) z.1
      · intro k
        by_cases hmin : 0 ≤ min z.1 k
        · let R := periodicDyadicScale (min z.1 k)
          have hR : 1 ≤ R := by
            simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hmin
          let d := periodicPacketDistance R z.2
          have hd : Measurable d := measurable_periodicPacketDistance_right R z.2
          have hdec : Measurable (fun w => ENNReal.ofReal (1 / (1 + d w) ^ 8)) :=
            ENNReal.measurable_ofReal.comp (measurable_const.div ((measurable_const.add hd).pow_const 8))
          calc
            _ ≤ ∫⁻ w, ENNReal.ofReal D * ENNReal.ofReal (1 / (1 + d w) ^ 8) ∂periodicPacketMeasure := by
              apply lintegral_mono
              intro w
              change ‖B z (k, w)‖ₑ ≤ ENNReal.ofReal D * ENNReal.ofReal (1 / (1 + d w) ^ 8)
              rw [← ENNReal.ofReal_mul hD, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal ((hkernel z (k, w)).trans_eq (by
                change D / (1 + d w) ^ 8 = D * (1 / (1 + d w) ^ 8)
                ring))
            _ ≤ ENNReal.ofReal D * ENNReal.ofReal A := by
              rw [lintegral_const_mul _ hdec]
              exact mul_le_mul_right (hradial hR z.2).1 _
            _ = _ := (ENNReal.ofReal_mul hD).symm
        · have hz (w : PacketTorus × WaveVector) : B z (k, w) = 0 :=
            hsmall z (k, w) (le_of_not_ge hmin)
          simp only [hz, enorm_zero, lintegral_zero, zero_le]
      · intro k hk w
        have hz : B z (k, w) = 0 := hgap z (k, w) hk
        simp only [hz, enorm_zero]
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- Uniform absolute row tail from phase decay and the three overlapping
    dyadic scale slices. -/
theorem lintegral_periodicPhaseKernel_row_tail_le (B : PeriodicFramePhase → PeriodicFramePhase → ℂ)
    (hB : Measurable (Function.uncurry B))
    (hsmall : ∀ z w, min z.1 w.1 ≤ 0 → B z w = 0)
    (hgap : ∀ z w, w.1 + 2 ≤ z.1 ∨ z.1 + 2 ≤ w.1 → B z w = 0) (m : ℕ)
    (hdecay : ∃ C ≥ (0 : ℝ), ∀ z w, ‖B z w‖ ≤ C / (1 + periodicDyadicPhaseDistance z w) ^ (m + 8)) :
    ∃ C ≥ (0 : ℝ), ∀ (z : PeriodicFramePhase) {L : ℝ}, 0 < L →
      (∫⁻ w in {w | L ≤ periodicDyadicPhaseDistance z w},
        ‖B z w‖ₑ ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal (C / L ^ m) := by
  obtain ⟨C, hC, hslice⟩ := lintegral_periodicPhaseKernel_slice_tail_le B hsmall m hdecay
  refine ⟨3 * C, by positivity, fun z L hL => ?_⟩
  let E := {w | L ≤ periodicDyadicPhaseDistance z w}
  let K (w : PeriodicFramePhase) := ‖B z w‖ₑ
  have hE : MeasurableSet E := measurableSet_le measurable_const (measurable_periodicDyadicPhaseDistance_right z)
  have hoff (k : ℤ) (hsep : k + 2 ≤ z.1 ∨ z.1 + 2 ≤ k) (w : PacketTorus × WaveVector) : K (k, w) = 0 := by
    have hz : B z (k, w) = 0 := hgap z (k, w) hsep
    simp only [K, hz, enorm_zero]
  change (∫⁻ w in E, K w ∂periodicMultiscaleMeasure) ≤ _
  calc
    _ ≤ (3 : ℝ≥0∞) * ENNReal.ofReal (C / L ^ m) := lintegral_multiscale_restrict_le_of_three_slices K
      (measurable_enorm_kernel_slice hB z) hE z.1 (fun k => hslice z k hL) hoff
    _ = _ := by
      rw [show 3 * C / L ^ m = 3 * (C / L ^ m) by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num

theorem measurable_periodicDyadicGaussianKernel : Measurable (Function.uncurry periodicDyadicGaussianKernel) := by
  unfold periodicDyadicGaussianKernel
  exact measurable_periodicMultiscaleKernel (fun k => periodicGaussianWindow (periodicDyadicScale k))
    periodicDyadicBandModes periodicDyadicBand

/-- Uniform absolute mass of the scalar dyadic Gaussian kernel on a row. -/
theorem lintegral_periodicDyadicGaussianKernel_row_le :
    ∃ C ≥ (0 : ℝ), ∀ z : PeriodicFramePhase,
      (∫⁻ w, ‖periodicDyadicGaussianKernel z w‖ₑ ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal C :=
  lintegral_periodicPhaseKernel_row_le periodicDyadicGaussianKernel measurable_periodicDyadicGaussianKernel
    (fun _ _ h => periodicDyadicGaussianKernel_zero_of_min_nonpos h)
    (fun _ _ h => periodicDyadicMultiscaleKernel_eq_zero_of_scale_gap h)
    (norm_periodicDyadicGaussianKernel_le_distance 8)

/-- Uniform absolute tail of the scalar dyadic Gaussian kernel on a row. -/
theorem lintegral_periodicDyadicGaussianKernel_row_tail_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (z : PeriodicFramePhase) {L : ℝ}, 0 < L →
      (∫⁻ w in {w | L ≤ periodicDyadicPhaseDistance z w},
        ‖periodicDyadicGaussianKernel z w‖ₑ ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal (C / L ^ m) :=
  lintegral_periodicPhaseKernel_row_tail_le periodicDyadicGaussianKernel measurable_periodicDyadicGaussianKernel
    (fun _ _ h => periodicDyadicGaussianKernel_zero_of_min_nonpos h)
    (fun _ _ h => periodicDyadicMultiscaleKernel_eq_zero_of_scale_gap h) m
    (norm_periodicDyadicGaussianKernel_le_distance (m + 8))

/-- The matching column tail, with the same constant by symmetry. -/
theorem lintegral_periodicDyadicGaussianKernel_column_tail_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (w : PeriodicFramePhase) {L : ℝ}, 0 < L →
      (∫⁻ z in {z | L ≤ periodicDyadicPhaseDistance z w},
        ‖periodicDyadicGaussianKernel z w‖ₑ ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal (C / L ^ m) := by
  obtain ⟨C, hC, hrow⟩ := lintegral_periodicDyadicGaussianKernel_row_tail_le m
  refine ⟨C, hC, fun w L hL => ?_⟩
  have hset : {z | L ≤ periodicDyadicPhaseDistance z w} = {z | L ≤ periodicDyadicPhaseDistance w z} := by
    ext z
    simp only [mem_setOf_eq, periodicDyadicPhaseDistance_comm z w]
  rw [hset]
  calc
    _ = ∫⁻ z in {z | L ≤ periodicDyadicPhaseDistance w z},
          ‖periodicDyadicGaussianKernel w z‖ₑ ∂periodicMultiscaleMeasure := by
      apply lintegral_congr
      intro z
      rw [← ofReal_norm, ← ofReal_norm, norm_periodicDyadicGaussianKernel_comm]
    _ ≤ _ := hrow w hL

/-- The synthesis of data restricted to `core` leaks into a separated
    `exterior` by at most the squared Schur tail. The constant is independent
    of the number of sets used to cover either region. -/
theorem lintegral_periodicDyadicGaussianIsometry_restrict_le_of_separation (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {core exterior : Set PeriodicFramePhase},
      ∀ (hcore : MeasurableSet core), MeasurableSet exterior → ∀ {L : ℝ}, 0 < L →
      (∀ z ∈ exterior, ∀ w ∈ core, L ≤ periodicDyadicPhaseDistance z w) →
      ∀ F : PeriodicMultiscaleL2,
      let a := core.indicator (fun _ => (1 : ℝ))
      let ha : Measurable a := measurable_const.indicator hcore
      let hb : ∀ w, |a w| ≤ 1 := fun w => by by_cases hw : w ∈ core <;> simp [a, hw]
      let V := periodicDyadicGaussianIsometry
      let f := (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
        periodicMeanZeroComplete _ V.toContinuousLinearMap) (realL2Multiplier a ha hb F)
      (∫⁻ z in exterior, ‖periodicMultiscaleTransform
        (fun k => periodicGaussianWindow (periodicDyadicScale k)) periodicDyadicBandModes periodicDyadicBand f z‖ₑ ^ (2 : ℕ)
        ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal (C / L ^ m) ^ (2 : ℕ) *
          ∫⁻ w in core, ‖F w‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure := by
  obtain ⟨C, hC, hrow⟩ := lintegral_periodicDyadicGaussianKernel_row_tail_le m
  refine ⟨C, hC, ?_⟩
  intro core exterior hcore hexterior L hL hsep F a ha hb V f
  have hrow_core : ∀ᵐ z ∂periodicMultiscaleMeasure.restrict exterior,
      (∫⁻ w in core, ‖periodicDyadicGaussianKernel z w‖ₑ ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal (C / L ^ m) := by
    filter_upwards [ae_restrict_mem hexterior] with z hz
    calc
      _ ≤ ∫⁻ w in {w | L ≤ periodicDyadicPhaseDistance z w}, ‖periodicDyadicGaussianKernel z w‖ₑ
          ∂periodicMultiscaleMeasure := lintegral_mono' (Measure.restrict_mono (hsep z hz) le_rfl) le_rfl
      _ ≤ _ := hrow z hL
  have hcol_exterior : ∀ᵐ w ∂periodicMultiscaleMeasure.restrict core,
      (∫⁻ z in exterior, ‖periodicDyadicGaussianKernel z w‖ₑ ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal (C / L ^ m) := by
    filter_upwards [ae_restrict_mem hcore] with w hw
    have hsub : exterior ⊆ {z | L ≤ periodicDyadicPhaseDistance w z} := fun z hz => by
      simpa only [periodicDyadicPhaseDistance_comm w z, mem_setOf_eq] using hsep z hz w hw
    calc
      _ = ∫⁻ z in exterior, ‖periodicDyadicGaussianKernel w z‖ₑ ∂periodicMultiscaleMeasure := by
        apply lintegral_congr
        intro z
        rw [← ofReal_norm, ← ofReal_norm, norm_periodicDyadicGaussianKernel_comm]
      _ ≤ ∫⁻ z in {z | L ≤ periodicDyadicPhaseDistance w z}, ‖periodicDyadicGaussianKernel w z‖ₑ
          ∂periodicMultiscaleMeasure := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
      _ ≤ _ := hrow w hL
  rw [pow_two]
  exact lintegral_periodicMultiscaleAdjoint_restrict_le _ _ _
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) periodicDyadicBandModes_zero_notMem hcore F hrow_core hcol_exterior

private theorem lintegral_sq_eq_ofReal_normSq_periodicMultiscale (F : PeriodicMultiscaleL2) :
    (∫⁻ w, ‖F w‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure) = ENNReal.ofReal (‖F‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast ((∫⁻ w, ‖F w‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure) ^ (1 / (2 : ℝ))) 2,
    ← ENNReal.rpow_mul]
  norm_num

/-- Operator norm of the remainder after applying `Q` to the output of `T`. -/
noncomputable def antiWickRetentionError {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q T : H →L[ℂ] H) : ℝ := ‖(1 - Q).comp T‖

/-- A mask whose deficit on `buffer` is at most `δ` retains the synthesis
    of coefficients on `core` when the complement of `buffer` is separated
    from `core`. The error is uniform over finite unions of tubes. -/
theorem norm_periodicDyadicAntiWick_core_retention (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {core buffer : Set PeriodicFramePhase},
      ∀ (hcore : MeasurableSet core), MeasurableSet buffer → ∀ {L δ : ℝ}, 0 < L →
      (∀ z ∈ bufferᶜ, ∀ w ∈ core, L ≤ periodicDyadicPhaseDistance z w) →
      ∀ (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (hb : ∀ w, |a w| ≤ 1),
      (∀ w, 0 ≤ a w) → (∀ w ∈ buffer, 1 - a w ≤ δ) →
      let χ := core.indicator (fun _ => (1 : ℝ))
      let hχ : Measurable χ := measurable_const.indicator hcore
      let hχ₁ : ∀ w, |χ w| ≤ 1 := fun w => by by_cases hw : w ∈ core <;> simp [χ, hw]
      let V := periodicDyadicGaussianIsometry
      let T := @antiWick PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V χ hχ hχ₁
      let Q := @antiWick PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V a ha hb
      @antiWickRetentionError PeriodicMeanZeroL2 _ _ Q T ≤ Real.sqrt (δ ^ 2 + (C / L ^ m) ^ 2) := by
  obtain ⟨C, hC, hSchur⟩ := lintegral_periodicDyadicGaussianIsometry_restrict_le_of_separation m
  refine ⟨C, hC, ?_⟩
  intro core buffer hcore hbuffer L δ hL hsep a ha hb hnonneg hmask χ hχ hχ₁ V T Q
  have hT := @norm_antiWick_le_one PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V χ hχ hχ₁
  unfold antiWickRetentionError
  refine @norm_antiWick_compl_comp_le_of_core_tail PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete
    _ _ V a ha hb hnonneg T hT buffer hbuffer δ (C / L ^ m) hmask ?_
  intro f
  let U := V (T f)
  let μ := periodicMultiscaleMeasure
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  have hi : Integrable (fun z => ‖U z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hrepr := coeFn_periodicMultiscaleIsometry g periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) (T f)
  have hrepr' : (U : PeriodicFramePhase → ℂ) =ᶠ[ae (μ.restrict bufferᶜ)]
      periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand (T f) :=
    hrepr.filter_mono (ae_mono Measure.restrict_le_self)
  have htail := hSchur hcore hbuffer.compl hL hsep (V f)
  change (∫⁻ z in bufferᶜ, ‖periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand (T f) z‖ₑ ^ (2 : ℕ) ∂μ) ≤
    ENNReal.ofReal (C / L ^ m) ^ (2 : ℕ) * ∫⁻ w in core, ‖V f w‖ₑ ^ (2 : ℕ) ∂μ at htail
  have hcore_norm : (∫⁻ w in core, ‖V f w‖ₑ ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
    calc
      _ ≤ ∫⁻ w, ‖V f w‖ₑ ^ (2 : ℕ) ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by rw [lintegral_sq_eq_ofReal_normSq_periodicMultiscale, V.norm_map]
  have hCN : 0 ≤ C / L ^ m := div_nonneg hC (pow_nonneg hL.le _)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp
  calc
    _ = ∫⁻ z in bufferᶜ, ‖U z‖ₑ ^ (2 : ℕ) ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)]
      exact lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]
    _ = ∫⁻ z in bufferᶜ,
        ‖periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand (T f) z‖ₑ ^ (2 : ℕ) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hrepr'] with z hz
      rw [show U z = _ from hz]
    _ ≤ ENNReal.ofReal (C / L ^ m) ^ (2 : ℕ) * ENNReal.ofReal (‖f‖ ^ 2) :=
      htail.trans (mul_le_mul_right hcore_norm _)
    _ = _ := by rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hCN]

end NavierStokes
