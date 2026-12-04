import PeriodicPacketGridAverage
import PeriodicDyadicSchur

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

private theorem periodicTorusMeasure_eq_addCircleProduct :
    periodicTorusMeasure = Measure.pi (fun _ : Fin 3 => @volume UnitAddCircle (AddCircle.measureSpace 1)) := by
  have h : @volume UnitAddCircle instMeasureSpaceUnitAddCircle =
      @volume UnitAddCircle (AddCircle.measureSpace 1) := by
    change AddCircle.haarAddCircle = _
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    norm_num
  change Measure.pi (fun _ : Fin 3 => @volume UnitAddCircle instMeasureSpaceUnitAddCircle) = _
  simp only [h]

instance : IsFiniteMeasure periodicTorusMeasure := by
  rw [periodicTorusMeasure_eq_addCircleProduct]
  infer_instance

/-- The zero modulation in the mixed-scale Schur integral bounds the
    spatial inverse-power integral on the torus by the spatial volume scale. -/
theorem periodicTorus_integral_inversePow_eight_le :
    ∃ A ≥ (0 : ℝ), ∀ {R : ℝ}, 0 < R → ∀ x : PacketTorus,
      (∫ y, 1 / (1 + R * ‖y - x‖) ^ (8 : ℕ) ∂periodicTorusMeasure) ≤ A * (1 / R) ^ 3 := by
  obtain ⟨A, hA, hSchur⟩ := lintegral_periodicPacketMixedDistance_inverse_pow 0
  refine ⟨A, hA, ?_⟩
  intro R hR x
  let f (y : PacketTorus) := 1 / (1 + R * ‖y - x‖) ^ (8 : ℕ)
  let z : PacketTorus × WaveVector := (x, 0)
  let d := periodicPacketMixedDistance R 1 z
  let F (w : PacketTorus × WaveVector) := ENNReal.ofReal (1 / (1 + d w) ^ (8 : ℕ))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (measurable_const.div ((measurable_const.add (measurable_periodicPacketMixedDistance_right R 1 z)).pow_const _))
  have hf : Continuous f := by
    apply continuous_const.div ((continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const).norm)).pow 8)
    intro y
    exact (pow_pos (by positivity : 0 < 1 + R * ‖y - x‖) 8).ne'
  have hfI : Integrable f periodicTorusMeasure := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hdiag : ENNReal.ofReal (∫ y, f y ∂periodicTorusMeasure) ≤ ∫⁻ w, F w ∂periodicPacketMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal hfI (Eventually.of_forall fun y => by dsimp [f]; positivity)]
    change _ ≤ ∫⁻ w, F w ∂periodicTorusMeasure.prod (Measure.count : Measure WaveVector)
    rw [lintegral_prod F hF.aemeasurable]
    apply lintegral_mono
    intro y
    change ENNReal.ofReal (f y) ≤ ∫⁻ n : WaveVector, F (y, n) ∂Measure.count
    rw [lintegral_count]
    have hzero : ENNReal.ofReal (f y) = F (y, 0) := by
      simp [f, F, d, z, periodicPacketMixedDistance, norm_sub_rev y x, frequencyMagnitude]
    rw [hzero]
    exact ENNReal.le_tsum (0 : WaveVector)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A * (1 / R) ^ 3)).1
    (hdiag.trans (hSchur hR (le_refl (1 : ℝ)) z).1)

/-- A fixed-radius far part of the actual grid gains an inverse power of
    its normalized separation, together with the spatial Schur volume. -/
theorem periodicPacketGrid_inversePow_tail_le (m : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ {N : ℕ} [NeZero N] {R B L : ℝ},
      0 < R → 0 ≤ B → R / (N : ℝ) ≤ B → 0 < L →
      ∀ (x : PacketTorus) (S : Finset (PeriodicPacketGrid N)),
        (∀ z ∈ S, L ≤ R * ‖periodicPacketGridPoint z - x‖) →
        (N : ℝ)⁻¹ ^ 3 * (∑ z ∈ S, 1 / (1 + R * ‖periodicPacketGridPoint z - x‖) ^ (m + 8)) ≤
          ((1 + B) ^ (8 : ℕ) * (A * (1 / R) ^ 3)) / L ^ m := by
  obtain ⟨A, hA, hSchur⟩ := periodicTorus_integral_inversePow_eight_le
  refine ⟨A, hA, ?_⟩
  intro N hN R B L hR hB hmesh hL x S hsep
  let r (z : PeriodicPacketGrid N) := 1 + R * ‖periodicPacketGridPoint z - x‖
  have hr (z : PeriodicPacketGrid N) : 0 < r z := by dsimp only [r]; positivity
  have hrow : (∑ z ∈ S, 1 / r z ^ (m + 8)) ≤ L⁻¹ ^ m * (∑ z : PeriodicPacketGrid N, 1 / r z ^ 8) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun z _ _ => by positivity) |>.trans' ?_
    refine Finset.sum_le_sum fun z hz => ?_
    have hLr : L ≤ r z := by dsimp only [r]; linarith only [hsep z hz]
    have hpow : (r z)⁻¹ ^ m ≤ L⁻¹ ^ m :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hr z).le) (inv_le_inv₀ (hr z) hL |>.2 hLr) _
    rw [pow_add, one_div, mul_inv_rev, ← inv_pow, ← inv_pow]
    simpa only [one_div, inv_pow, mul_comm] using
      mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (r z)⁻¹ ^ (8 : ℕ))
  have hGrid := periodicPacketGrid_inversePow_average_le_integral hR.le hB hmesh 8 x
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 3 * (L⁻¹ ^ m * ∑ z : PeriodicPacketGrid N, 1 / r z ^ 8) :=
      mul_le_mul_of_nonneg_left hrow (by positivity)
    _ = L⁻¹ ^ m * ((N : ℝ)⁻¹ ^ 3 * ∑ z : PeriodicPacketGrid N, 1 / r z ^ 8) := by ring
    _ ≤ L⁻¹ ^ m * ((1 + B) ^ (8 : ℕ) * (A * (1 / R) ^ 3)) := by
      refine mul_le_mul_of_nonneg_left (hGrid.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (hSchur hR x) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, inv_pow, mul_comm]

/-- Mixed phase distance from a sampled label to a fixed phase point. -/
noncomputable def periodicPacketGridMixedDistance {N : ℕ} (R S : ℝ)
    (x : PacketTorus × WaveVector) (w : PeriodicPacketGrid N × WaveVector) : ℝ :=
  periodicPacketMixedDistance R S (periodicPacketGridPoint w.1, w.2) x

private theorem periodicPacketMixedDistance_swap (R S : ℝ) (z w : PacketTorus × WaveVector) :
    periodicPacketMixedDistance R S w z = periodicPacketMixedDistance R S z w := by
  rw [periodicPacketMixedDistance, periodicPacketMixedDistance, norm_sub_rev w.1 z.1,
    show w.2 - z.2 = -(z.2 - w.2) by abel, frequencyMagnitude_neg]

private theorem ofReal_sum_integral_mixedInversePow_le {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (x : PacketTorus × WaveVector) (P : Finset WaveVector) :
    ENNReal.ofReal (∑ n ∈ P, ∫ y, 1 / (1 + periodicPacketMixedDistance R S x (y, n)) ^ (8 : ℕ)
      ∂periodicTorusMeasure) ≤
      ∫⁻ w, ENNReal.ofReal (1 / (1 + periodicPacketMixedDistance R S x w) ^ (8 : ℕ))
        ∂periodicPacketMeasure := by
  let f (w : PacketTorus × WaveVector) := 1 / (1 + periodicPacketMixedDistance R S x w) ^ (8 : ℕ)
  let F (w : PacketTorus × WaveVector) := ENNReal.ofReal (f w)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (measurable_const.div ((measurable_const.add (measurable_periodicPacketMixedDistance_right R S x)).pow_const _))
  have hn (w : PacketTorus × WaveVector) : 0 ≤ f w := by
    apply div_nonneg zero_le_one
    exact pow_nonneg (add_nonneg zero_le_one (periodicPacketMixedDistance_nonneg hR hS x w)) _
  have hi (n : WaveVector) : Integrable (fun y => f (y, n)) periodicTorusMeasure := by
    have hd : Continuous (fun y : PacketTorus => periodicPacketMixedDistance R S x (y, n)) := by
      change Continuous (fun y : PacketTorus => R * ‖x.1 - y‖ + frequencyMagnitude (x.2 - n) / S)
      exact (continuous_const.mul (continuous_const.sub continuous_id).norm).add continuous_const
    have hf : Continuous (fun y => f (y, n)) :=
      continuous_const.div ((continuous_const.add hd).pow 8) fun y =>
        (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (periodicPacketMixedDistance_nonneg hR hS x (y, n))) _).ne'
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ENNReal.ofReal (∑ n ∈ P, ∫ y, f (y, n) ∂periodicTorusMeasure) ≤ ∫⁻ w, F w ∂periodicPacketMeasure
  rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => integral_nonneg fun y => hn (y, n))]
  calc
    _ = ∑ n ∈ P, ∫⁻ y, F (y, n) ∂periodicTorusMeasure := by
      exact Finset.sum_congr rfl fun n _ => ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall
        fun y => hn (y, n))
    _ = ∫⁻ y, ∑ n ∈ P, F (y, n) ∂periodicTorusMeasure :=
      (lintegral_finset_sum _ fun n _ => hF.comp (measurable_id.prodMk measurable_const)).symm
    _ ≤ ∫⁻ w, F w ∂periodicPacketMeasure := by
      change _ ≤ ∫⁻ w, F w ∂periodicTorusMeasure.prod (Measure.count : Measure WaveVector)
      rw [lintegral_prod F hF.aemeasurable]
      apply lintegral_mono
      intro y
      change ∑ n ∈ P, F (y, n) ≤ ∫⁻ n : WaveVector, F (y, n) ∂Measure.count
      rw [lintegral_count]
      exact ENNReal.sum_le_tsum P

/-- The mixed Schur row and its far restriction on any finite set of
    sampled phase labels, with the exact normalized spatial grid weight. -/
theorem periodicPacketGrid_mixedInversePow_row_tail_le :
    ∃ A ≥ (0 : ℝ), ∀ {N : ℕ} [NeZero N] {R S B : ℝ},
      0 < R → 1 ≤ S → 0 ≤ B → R / (N : ℝ) ≤ B →
      ∀ (x : PacketTorus × WaveVector),
        let d := periodicPacketGridMixedDistance (N := N) R S x
        (∀ P : Finset (PeriodicPacketGrid N × WaveVector),
          (N : ℝ)⁻¹ ^ 3 * (∑ w ∈ P, 1 / (1 + d w) ^ (8 : ℕ)) ≤
            (1 + B) ^ (8 : ℕ) * (A * (S / R) ^ 3)) ∧
        ∀ (m : ℕ) {L : ℝ}, 0 < L → ∀ P : Finset (PeriodicPacketGrid N × WaveVector),
          (∀ w ∈ P, L ≤ d w) →
          (N : ℝ)⁻¹ ^ 3 * (∑ w ∈ P, 1 / (1 + d w) ^ (m + 8)) ≤
            ((1 + B) ^ (8 : ℕ) * (A * (S / R) ^ 3)) / L ^ m := by
  classical
  obtain ⟨A, hA, hSchur⟩ := lintegral_periodicPacketMixedDistance_inverse_pow 0
  refine ⟨A, hA, ?_⟩
  intro N hN R S B hR hS hB hmesh x d
  have hn (w : PeriodicPacketGrid N × WaveVector) : 0 ≤ d w :=
    periodicPacketMixedDistance_nonneg hR.le (zero_le_one.trans hS) _ _
  have hrow (P : Finset (PeriodicPacketGrid N × WaveVector)) :
      (N : ℝ)⁻¹ ^ 3 * (∑ w ∈ P, 1 / (1 + d w) ^ (8 : ℕ)) ≤
        (1 + B) ^ (8 : ℕ) * (A * (S / R) ^ 3) := by
    let E := P.image Prod.snd
    let U : Finset (PeriodicPacketGrid N) := Finset.univ
    let f (w : PeriodicPacketGrid N × WaveVector) := 1 / (1 + d w) ^ (8 : ℕ)
    let g (n : WaveVector) := ∫ y, 1 / (1 + periodicPacketMixedDistance R S x (y, n)) ^ (8 : ℕ)
      ∂periodicTorusMeasure
    have hsub : P ⊆ U.product E := fun w hw => Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hw⟩
    have hslice (n : WaveVector) :
        (N : ℝ)⁻¹ ^ 3 * (∑ z ∈ U, f (z, n)) ≤ (1 + B) ^ (8 : ℕ) * g n := by
      have ha : 0 ≤ frequencyMagnitude (n - x.2) / S :=
        div_nonneg (frequencyMagnitude_nonneg _) (zero_le_one.trans hS)
      have h := periodicPacketGrid_offsetInversePow_average_le_integral hR.le hB ha hmesh 8 x.1
      dsimp only [g]
      simp_rw [← periodicPacketMixedDistance_swap R S x]
      simpa only [U, f, d, periodicPacketGridMixedDistance, periodicPacketMixedDistance] using h
    have hsum : (∑ n ∈ E, g n) ≤ A * (S / R) ^ 3 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A * (S / R) ^ 3)).1
        ((ofReal_sum_integral_mixedInversePow_le hR.le (zero_le_one.trans hS) x E).trans
          (hSchur hR hS x).1)
    calc
      _ ≤ (N : ℝ)⁻¹ ^ 3 * (∑ w ∈ U.product E, f w) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ =>
          div_nonneg zero_le_one (pow_nonneg (add_nonneg zero_le_one (hn w)) _)) (by positivity)
      _ = ∑ n ∈ E, (N : ℝ)⁻¹ ^ 3 * (∑ z ∈ U, f (z, n)) := by
        rw [show (∑ w ∈ U.product E, f w) = ∑ z ∈ U, ∑ n ∈ E, f (z, n) from
          Finset.sum_product U E f, Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ n ∈ E, (1 + B) ^ (8 : ℕ) * g n := Finset.sum_le_sum fun n _ => hslice n
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
  refine ⟨hrow, ?_⟩
  intro m L hL P hsep
  have hscale := hrow P
  have htail (w : PeriodicPacketGrid N × WaveVector) (hw : w ∈ P) :
      1 / (1 + d w) ^ (m + 8) ≤ L⁻¹ ^ m * (1 / (1 + d w) ^ (8 : ℕ)) := by
    have hr : 0 < 1 + d w := add_pos_of_pos_of_nonneg zero_lt_one (hn w)
    have hLr : L ≤ 1 + d w := by linarith only [hsep w hw]
    have hpow : (1 + d w)⁻¹ ^ m ≤ L⁻¹ ^ m :=
      pow_le_pow_left₀ (inv_nonneg.mpr hr.le) ((inv_le_inv₀ hr hL).2 hLr) _
    simpa only [one_div, pow_add, mul_inv_rev, inv_pow, mul_comm] using
      mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (1 + d w)⁻¹ ^ (8 : ℕ))
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 3 * (∑ w ∈ P, L⁻¹ ^ m * (1 / (1 + d w) ^ (8 : ℕ))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum htail) (by positivity)
    _ = L⁻¹ ^ m * ((N : ℝ)⁻¹ ^ 3 * ∑ w ∈ P, 1 / (1 + d w) ^ (8 : ℕ)) := by
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ L⁻¹ ^ m * ((1 + B) ^ (8 : ℕ) * (A * (S / R) ^ 3)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, inv_pow, mul_comm]

end NavierStokes
