import PeriodicAffineAnnularReceiverGateError

open MeasureTheory Set
open scoped Classical ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem exists_smooth_radial_annularGate {lo hi ε : ℝ}
    (hε : 0 < ε) (hlo : ε < lo) (hInt : lo + ε ≤ hi - ε) :
    ∃ p : V → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
      (∀ x, p x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, lo + ε ≤ (2 * Real.pi) * ‖x‖ → (2 * Real.pi) * ‖x‖ ≤ hi - ε → p x = 1) ∧
      (∀ x, (2 * Real.pi) * ‖x‖ ≤ lo - ε ∨ hi + ε ≤ (2 * Real.pi) * ‖x‖ → p x = 0) := by
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp only [c]; positivity
  let lower : ContDiffBump (0 : V) :=
    ⟨(lo - ε) / c, (lo + ε) / c, div_pos (sub_pos.mpr hlo) hc, (div_lt_div_iff_of_pos_right hc).mpr (by linarith)⟩
  let upper : ContDiffBump (0 : V) :=
    ⟨(hi - ε) / c, (hi + ε) / c, div_pos (by linarith) hc, (div_lt_div_iff_of_pos_right hc).mpr (by linarith)⟩
  let p (x : V) := (1 - lower x) * upper x
  have hpc : ContDiff ℝ ∞ p := (contDiff_const.sub lower.contDiff).mul upper.contDiff
  have hpS : HasCompactSupport p := by
    apply upper.hasCompactSupport.mono'
    intro x hx
    apply subset_closure
    exact fun h => hx (by simp [p, h])
  refine ⟨p, hpc, hpS, ?_, ?_, ?_⟩
  · intro x
    exact ⟨mul_nonneg (sub_nonneg.mpr lower.le_one) upper.nonneg,
      (mul_le_of_le_one_left upper.nonneg (sub_le_self _ lower.nonneg)).trans upper.le_one⟩
  · intro x hl hh
    have hLower : lower x = 0 := by
      by_contra h
      change x ∈ Function.support (lower : V → ℝ) at h
      rw [lower.support_eq, Metric.mem_ball, dist_zero_right] at h
      exact h.not_ge ((div_le_iff₀ hc).mpr (by simpa only [c, mul_comm] using hl))
    have hUpper : upper x = 1 := upper.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_div_iff₀ hc).mpr (by simpa only [c, mul_comm] using hh))
    simp [p, hLower, hUpper]
  · intro x hx
    rcases hx with hLo | hHi
    · have hLower : lower x = 1 := lower.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (le_div_iff₀ hc).mpr (by simpa only [c, mul_comm] using hLo))
      simp [p, hLower]
    · have hUpper : upper x = 0 := by
        by_contra h
        change x ∈ Function.support (upper : V → ℝ) at h
        rw [upper.support_eq, Metric.mem_ball, dist_zero_right] at h
        exact h.not_ge ((div_le_iff₀ hc).mpr (by simpa only [c, mul_comm] using hHi))
      simp [p, hUpper]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4100000 in
/-- Approximate the exact annular projection in the analysis norm by one
    smooth radial multiplier. The cutoff adjoint, physical section and
    sampled labels on the two sides are identical. -/
theorem exists_smoothAnnularReceiverGate_sameAnalysis_error_le {lo hi ε : ℝ}
    (hε : 0 < ε) (hlo : ε < lo) (hInt : lo + ε ≤ hi - ε) :
    ∃ p : V → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ (∀ x, p x ∈ Icc (0 : ℝ) 1) ∧
    ∀ {scale : ℝ}, 0 < scale → 2 ≤ (lo - ε) * scale / (2 * Real.pi) →
    ∀ (O : Finset WaveVector),
      (∀ n ≠ 0, n ∈ O ↔ lo * scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ hi * scale) →
    ∀ (e : Space ≃L[ℝ] Space) (center : Space) (θ : Space → Space) {M : ℝ},
      0 ≤ M → (∀ i : Fin 3, (∫ y, |e (θ y) i|) ≤ M) →
    ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (A : Finset GridPhase),
      let v := affineHighOutputReceiver scale e center θ
      let gO (n : WaveVector) : ℂ := if n ∈ O then 1 else 0
      let gp (n : WaveVector) : ℂ := p (scale⁻¹ • euclideanWaveVector n)
      let f (w : WaveVector → ℂ) (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (fun n => w n • v n) i
      let bandVolume (r : ℝ) := (4 * Real.pi / 3) *
        ((((r + ε) / (2 * Real.pi)) + 2 / scale) ^ 3 - (((r - ε) / (2 * Real.pi)) - 2 / scale) ^ 3)
      (∑ i : Fin 3, ∑ z ∈ A, ‖periodicDyadicDiscreteGaussianIsometry (f gO i) z -
          periodicDyadicDiscreteGaussianIsometry (f gp i) z‖ ^ 2) ≤
        3 * (bandVolume lo + bandVolume hi) * (scale⁻¹ ^ 3 * M ^ 2) := by
  obtain ⟨p, hp, hpS, hpRange, hpOne, hpZero⟩ := exists_smooth_radial_annularGate hε hlo hInt
  refine ⟨p, hp, hpS, hpRange, ?_⟩
  intro scale hs hLow O hO e center θ M hM hMass E hE₀ A v gO gp f bandVolume
  let D (r : ℝ) := E.filter (fun n => (r - ε) * scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ (r + ε) * scale)
  let layers := D lo ∪ D hi
  have hRead (n : WaveVector) : (2 * Real.pi) * ‖scale⁻¹ • euclideanWaveVector n‖ = frequencyMagnitude n / scale := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), frequencyMagnitude, ← norm_euclideanWaveVector_sq,
      Real.sqrt_sq (norm_nonneg _)]
    ring
  have hSame (n : WaveVector) (hn : n ∈ E) (hOut : n ∉ layers) : gO n = gp n := by
    have hn₀ : n ≠ 0 := fun h => hE₀ (h ▸ hn)
    have hl : ¬ ((lo - ε) * scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ (lo + ε) * scale) :=
      fun h => hOut (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩))
    have hh : ¬ ((hi - ε) * scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ (hi + ε) * scale) :=
      fun h => hOut (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h⟩))
    by_cases hMem : n ∈ O
    · obtain ⟨hl', hh'⟩ := (hO n hn₀).mp hMem
      have hLower : (lo + ε) * scale ≤ frequencyMagnitude n :=
        (lt_of_not_ge (fun h => hl ⟨(mul_le_mul_of_nonneg_right (by linarith) hs.le).trans hl', h⟩)).le
      have hUpper : frequencyMagnitude n ≤ (hi - ε) * scale :=
        (lt_of_not_ge (fun h => hh ⟨h, hh'.trans (mul_le_mul_of_nonneg_right (by linarith) hs.le)⟩)).le
      have hPin := hpOne (scale⁻¹ • euclideanWaveVector n)
      rw [hRead] at hPin
      simp only [gO, if_pos hMem, gp, hPin ((le_div_iff₀ hs).mpr hLower) ((div_le_iff₀ hs).mpr hUpper), Complex.ofReal_one]
    · have hEither : frequencyMagnitude n < lo * scale ∨ hi * scale < frequencyMagnitude n := by
        by_contra h
        exact hMem ((hO n hn₀).mpr ⟨le_of_not_gt (fun h' => h (Or.inl h')),
          le_of_not_gt (fun h' => h (Or.inr h'))⟩)
      have hFar : frequencyMagnitude n ≤ (lo - ε) * scale ∨ (hi + ε) * scale ≤ frequencyMagnitude n := by
        rcases hEither with h | h
        · exact Or.inl (lt_of_not_ge (fun h' => hl
            ⟨h', h.le.trans (mul_le_mul_of_nonneg_right (by linarith) hs.le)⟩)).le
        · exact Or.inr (lt_of_not_ge (fun h' => hh
            ⟨(mul_le_mul_of_nonneg_right (by linarith) hs.le).trans h.le, h'⟩)).le
      have hPout := hpZero (scale⁻¹ • euclideanWaveVector n)
      rw [hRead] at hPout
      rw [show gO n = 0 from if_neg hMem, show gp n = 0 by
        simp only [gp, hPout (hFar.imp ((div_le_iff₀ hs).mpr) ((le_div_iff₀ hs).mpr)), Complex.ofReal_zero]]
  have hDiff (n : WaveVector) (_ : n ∈ E) : ‖gO n - gp n‖ ≤ 1 := by
    have hP := hpRange (scale⁻¹ • euclideanWaveVector n)
    by_cases hMem : n ∈ O
    · rw [show gO n = 1 from if_pos hMem, show gp n = (p (scale⁻¹ • euclideanWaveVector n) : ℂ) from rfl,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_of_nonneg (sub_nonneg.mpr hP.2)).trans_le (sub_le_self _ hP.1)
    · rw [show gO n = 0 from if_neg hMem, zero_sub, norm_neg, show gp n = (p (scale⁻¹ • euclideanWaveVector n) : ℂ) from rfl,
        Complex.norm_real, Real.norm_of_nonneg hP.1]
      exact hP.2
  have hCount (r : ℝ) (hr : lo ≤ r) : ((D r).card : ℝ) * scale⁻¹ ^ 3 ≤ bandVolume r := by
    apply waveBoundaryLayer_card_le_scaled (a := r - ε) (b := r + ε) (D r) hs
    · exact hLow.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hs.le) (by positivity))
    · linarith
    · exact fun n hn => (Finset.mem_filter.mp hn).2
  have hLayers : (layers.card : ℝ) * scale⁻¹ ^ 3 ≤ bandVolume lo + bandVolume hi := by
    have hCard : (layers.card : ℝ) ≤ (D lo).card + (D hi).card := by exact_mod_cast Finset.card_union_le (D lo) (D hi)
    exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans
      (by rw [add_mul]; exact add_le_add (hCount lo le_rfl) (hCount hi (by linarith)))
  have hRaw := sum_sq_affineHighOutputReceiver_gateDifference_le hs hM e center θ hMass E layers hE₀ A gO gp hSame hDiff
  refine hRaw.trans ?_
  calc
    3 * (layers.card : ℝ) * (scale⁻¹ ^ 3 * M) ^ 2 =
        3 * ((layers.card : ℝ) * scale⁻¹ ^ 3) * (scale⁻¹ ^ 3 * M ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLayers (by norm_num)) (by positivity)

#print axioms exists_smoothAnnularReceiverGate_sameAnalysis_error_le

end NavierStokes
