import PeriodicGuardedAnnularFrequencyGap

open MeasureTheory Set
open scoped Classical ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "chart" => (EuclideanSpace.equiv (Fin 3) ℝ)

private def waveUnitTile (k : WaveVector) : Set V :=
  (chart : V → Space) ⁻¹' Set.pi univ (fun i => Ioc (k i : ℝ) ((k i : ℝ) + 1))

private theorem measurableSet_waveUnitTile (k : WaveVector) : MeasurableSet (waveUnitTile k) := by
  apply MeasurableSet.preimage _ (chart).continuous.measurable
  exact MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioc

private theorem volume_waveUnitTile (k : WaveVector) : (volume : Measure V) (waveUnitTile k) = 1 := by
  have h : MeasurePreserving (chart : V → Space) volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  unfold waveUnitTile
  rw [h.measure_preimage (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioc).nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one, Finset.prod_const_one]

private theorem disjoint_waveUnitTile {k l : WaveVector} (hkl : k ≠ l) :
    Disjoint (waveUnitTile k) (waveUnitTile l) := by
  rw [Set.disjoint_left]
  intro y hy hy'
  apply hkl
  funext i
  have h₁ := (mem_univ_pi.mp hy) i
  have h₂ := (mem_univ_pi.mp hy') i
  apply le_antisymm
  · by_contra hn
    have hi : l i + 1 ≤ k i := by omega
    have hi' : (l i : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast hi
    exact (not_lt_of_ge (h₂.2.trans hi')) h₁.1
  · by_contra hn
    have hi : k i + 1 ≤ l i := by omega
    have hi' : (k i : ℝ) + 1 ≤ (l i : ℝ) := by exact_mod_cast hi
    exact (not_lt_of_ge (h₁.2.trans hi')) h₂.1

private theorem norm_sub_euclideanWaveVector_lt_two {k : WaveVector} {y : V} (hy : y ∈ waveUnitTile k) :
    ‖y - euclideanWaveVector k‖ < 2 := by
  have hCoord (i : Fin 3) : ‖(y - euclideanWaveVector k) i‖ ^ 2 ≤ 1 := by
    have hi := (mem_univ_pi.mp hy) i
    have hNonneg : 0 ≤ y i - (k i : ℝ) := sub_nonneg.mpr hi.1.le
    have hUpper : y i - (k i : ℝ) ≤ 1 := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hi.2)
    change ‖y i - (k i : ℝ)‖ ^ 2 ≤ (1 : ℝ)
    rw [Real.norm_of_nonneg hNonneg]
    simpa only [one_pow] using pow_le_pow_left₀ hNonneg hUpper 2
  have hSq : ‖y - euclideanWaveVector k‖ ^ 2 ≤ 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun i _ => hCoord i).trans_eq (by simp)
  nlinarith only [hSq, norm_nonneg (y - euclideanWaveVector k)]

set_option maxHeartbeats 2800000 in
/-- Unit cubes at distinct integer frequencies are disjoint. A layer
    between radii `a` and `b` therefore has at most the volume of the
    layer with both radii displaced by two. -/
theorem waveBoundaryLayer_card_le (S : Finset WaveVector) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hS : ∀ k ∈ S, a ≤ ‖euclideanWaveVector k‖ ∧ ‖euclideanWaveVector k‖ ≤ b) :
    (S.card : ℝ) ≤ (4 * Real.pi / 3) * ((b + 2) ^ 3 - (a - 2) ^ 3) := by
  let U := ⋃ k ∈ S, waveUnitTile k
  let B₀ := Metric.ball (0 : V) (a - 2)
  let B₁ := Metric.ball (0 : V) (b + 2)
  let vol : Measure V := volume
  have hPair : (S : Set WaveVector).PairwiseDisjoint waveUnitTile := fun _ _ _ _ h => disjoint_waveUnitTile h
  have hU : vol U = S.card := by
    rw [show vol U = ∑ k ∈ S, vol (waveUnitTile k) from
      measure_biUnion_finset hPair (fun k _ => measurableSet_waveUnitTile k)]
    simp [vol, volume_waveUnitTile]
  have hSub : U ⊆ B₁ \ B₀ := by
    intro y hy
    rcases mem_iUnion.mp hy with ⟨k, hk⟩
    rcases mem_iUnion.mp hk with ⟨hk, hTile⟩
    have hDistance := norm_sub_euclideanWaveVector_lt_two hTile
    have h₁ : ‖y‖ ≤ ‖y - euclideanWaveVector k‖ + ‖euclideanWaveVector k‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - euclideanWaveVector k) (euclideanWaveVector k)
    have h₂ : ‖euclideanWaveVector k‖ ≤ ‖y‖ + ‖y - euclideanWaveVector k‖ := by
      have h := norm_sub_le y (y - euclideanWaveVector k)
      simpa only [sub_sub_cancel] using h
    refine ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith only [h₁, hDistance, (hS k hk).2]), ?_⟩
    intro h
    have hLow : ‖y‖ < a - 2 := by simpa only [B₀, Metric.mem_ball, dist_zero_right] using h
    linarith only [hLow, h₂, hDistance, (hS k hk).1]
  have hB : B₀ ⊆ B₁ := Metric.ball_subset_ball (by linarith)
  have hOuter : vol B₁ ≠ ∞ := measure_ball_ne_top
  have hInner : vol B₀ ≠ ∞ := measure_ball_ne_top
  have hDiff : vol (B₁ \ B₀) = vol B₁ - vol B₀ := measure_diff hB measurableSet_ball.nullMeasurableSet hInner
  have hCount : (S.card : ℝ) ≤ (vol B₁ - vol B₀).toReal := by
    have hBound : (S.card : ℝ≥0∞) ≤ vol B₁ - vol B₀ := by
      rw [← hU, ← hDiff]
      exact measure_mono hSub
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (ne_top_of_le_ne_top hOuter tsub_le_self) hBound
  refine hCount.trans_eq ?_
  rw [ENNReal.toReal_sub_of_le (measure_mono hB) hOuter]
  dsimp only [vol, B₀, B₁]
  simp only [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3), ENNReal.toReal_ofReal (sub_nonneg.mpr ha),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ b + 2)]
  ring

/-- The same count in normalized physical frequencies. At a fixed center
    radius, the normalized volume tends to zero with the layer width and
    the reciprocal scale. -/
theorem waveBoundaryLayer_card_le_scaled (S : Finset WaveVector) {a b scale : ℝ}
    (hScale : 0 < scale) (ha : 2 ≤ a * scale / (2 * Real.pi)) (hab : a ≤ b)
    (hS : ∀ k ∈ S, a * scale ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ b * scale) :
    (S.card : ℝ) * scale⁻¹ ^ 3 ≤ (4 * Real.pi / 3) *
      ((b / (2 * Real.pi) + 2 / scale) ^ 3 - (a / (2 * Real.pi) - 2 / scale) ^ 3) := by
  have hC : 0 < 2 * Real.pi := by positivity
  have hEq (k : WaveVector) : frequencyMagnitude k = (2 * Real.pi) * ‖euclideanWaveVector k‖ := by
    rw [frequencyMagnitude, ← norm_euclideanWaveVector_sq, Real.sqrt_sq (norm_nonneg _)]
  have hR : ∀ k ∈ S, a * scale / (2 * Real.pi) ≤ ‖euclideanWaveVector k‖ ∧
      ‖euclideanWaveVector k‖ ≤ b * scale / (2 * Real.pi) := by
    intro k hk
    obtain ⟨hl, hh⟩ := hS k hk
    rw [hEq] at hl hh
    exact ⟨(div_le_iff₀ hC).mpr (by simpa only [mul_comm (2 * Real.pi)] using hl),
      (le_div_iff₀ hC).mpr (by simpa only [mul_comm (2 * Real.pi)] using hh)⟩
  have hCount := waveBoundaryLayer_card_le S ha
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab hScale.le) hC.le) hR
  refine (mul_le_mul_of_nonneg_right hCount (by positivity)).trans_eq ?_
  field_simp [hScale.ne', Real.pi_ne_zero]

#print axioms waveBoundaryLayer_card_le
#print axioms waveBoundaryLayer_card_le_scaled

end NavierStokes
