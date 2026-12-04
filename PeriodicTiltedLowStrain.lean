import PeriodicTiltedLowStrainWork

open Set

namespace NavierStokes

private theorem sum_nonneg_union_le (w : Space → Space) (F G : Finset WaveVector) :
    (∑ n ∈ F ∪ G, velocityModeEnergy w n) ≤
      (∑ n ∈ F, velocityModeEnergy w n) + (∑ n ∈ G, velocityModeEnergy w n) := by
  classical
  have hsub : (F ∪ G) \ F ⊆ G := by
    intro n hn
    obtain ⟨hU, hF⟩ := Finset.mem_sdiff.mp hn
    exact (Finset.mem_union.mp hU).resolve_left hF
  calc
    _ = (∑ n ∈ (F ∪ G) \ F, velocityModeEnergy w n) + ∑ n ∈ F, velocityModeEnergy w n :=
      (Finset.sum_sdiff Finset.subset_union_left).symm
    _ ≤ (∑ n ∈ G, velocityModeEnergy w n) + ∑ n ∈ F, velocityModeEnergy w n :=
      add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => velocityModeEnergy_nonneg w n)) le_rfl
    _ = _ := add_comm _ _

private theorem periodicTiltedLowStrainModes_subset_neighboringBands
    {j : ℤ} {L : ℝ} (hL : 2 * L ≤ periodicDyadicScale j) :
    periodicTiltedLowStrainModes (periodicDyadicScale j) L ⊆
      periodicDyadicBandModes (j - 1) ∪ periodicDyadicBandModes j ∪ periodicDyadicBandModes (j + 1) := by
  let a := periodicDyadicScale j
  have ha : 0 < a := periodicDyadicScale_pos j
  have hlo : periodicDyadicScale (j - 1) = a / 2 := by
    rw [periodicDyadicScale, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rfl
  have hhi : periodicDyadicScale (j + 1) = 2 * a := by
    rw [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    rfl
  intro n hn
  obtain ⟨_, hLower, hUpper⟩ := Finset.mem_filter.mp hn
  by_cases hl : frequencyMagnitude n ≤ a
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply mem_periodicDyadicBandModes.mpr
    rw [hlo]
    exact ⟨by linarith only [hLower, hL], by linarith only [hl, ha]⟩
  by_cases hh : frequencyMagnitude n < 4 * a
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_periodicDyadicBandModes.mpr ⟨lt_of_not_ge hl, hh⟩))
  · apply Finset.mem_union_right
    apply mem_periodicDyadicBandModes.mpr
    rw [hhi]
    exact ⟨by linarith only [le_of_not_gt hh, ha], by linarith only [hUpper, hL, ha]⟩

private theorem periodicH3BandEnergy_relative_tilt_of_cap
    {u : Velocity} {θ b t : ℝ} {K j k : ℤ} (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hCap : periodicTiltedH3BandEnergy u θ K k t ≤ b) :
    (periodicDyadicScale k / periodicDyadicScale j) ^ θ * periodicH3BandEnergy u k t ≤
      periodicH3BandEnergy u j t := by
  let a := periodicDyadicScale j
  let c := periodicDyadicScale K
  let d := periodicDyadicScale k
  have ha : 0 < a := periodicDyadicScale_pos j
  have hc : 0 < c := periodicDyadicScale_pos K
  have hd : 0 < d := periodicDyadicScale_pos k
  have hWeight : (a / c) ^ θ * (d / a) ^ θ = (d / c) ^ θ := by
    rw [← Real.mul_rpow (div_nonneg ha.le hc.le) (div_nonneg hd.le ha.le)]
    congr 1
    field_simp
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (div_pos ha hc) θ)
  calc
    (a / c) ^ θ * ((d / a) ^ θ * periodicH3BandEnergy u k t) =
        periodicTiltedH3BandEnergy u θ K k t := by rw [← mul_assoc, hWeight]; rfl
    _ ≤ b := hCap
    _ = (a / c) ^ θ * periodicH3BandEnergy u j t := hHit.symm

set_option maxHeartbeats 950000 in
private theorem sum_velocityModeEnergy_periodicTiltedLowStrainModes_le_of_lowerCap
    {u : Velocity} {t θ b L : ℝ} {K j : ℤ} (hj : K ≤ j) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hL : 2 * L ≤ periodicDyadicScale j)
    (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hCap : ∀ k ≥ K, periodicTiltedH3BandEnergy u θ K k t ≤ b)
    (hLowerCap : periodicTiltedH3BandEnergy u θ K (j - 1) t ≤ b) :
    (∑ n ∈ periodicTiltedLowStrainModes (periodicDyadicScale j) L,
        velocityModeEnergy (fun x => u (x, t)) n) ≤
      130 * ∑ n ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, t)) n := by
  classical
  let a := periodicDyadicScale j
  let w (x : Space) := u (x, t)
  let E (k : ℤ) := ∑ n ∈ periodicDyadicBandModes k, velocityModeEnergy w n
  have ha : 0 < a := periodicDyadicScale_pos j
  have hE (k : ℤ) : 0 ≤ E k := Finset.sum_nonneg fun n _ => velocityModeEnergy_nonneg w n
  have hMinus : periodicDyadicScale (j - 1) = a / 2 := by
    rw [periodicDyadicScale, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rfl
  have hPlus : periodicDyadicScale (j + 1) = 2 * a := by
    rw [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    rfl
  have hMinusCap := periodicH3BandEnergy_relative_tilt_of_cap (k := j - 1) hHit hLowerCap
  change (periodicDyadicScale (j - 1) / a) ^ θ *
    (periodicDyadicScale (j - 1) ^ (6 : ℕ) * E (j - 1)) ≤ a ^ (6 : ℕ) * E j at hMinusCap
  rw [hMinus, show (a / 2) / a = 1 / 2 by field_simp [ha.ne']] at hMinusCap
  have hTiltMinus : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ θ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hθ₁
  have hBelow : E (j - 1) ≤ 128 * E j := by
    have h := (mul_le_mul_of_nonneg_right hTiltMinus
      (mul_nonneg (pow_nonneg (by positivity) _) (hE (j - 1)))).trans hMinusCap
    have h' : a ^ (6 : ℕ) * (E (j - 1) / 128) ≤ a ^ (6 : ℕ) * E j := by
      convert h using 1
      ring
    have h'' := le_of_mul_le_mul_left h' (pow_pos ha _)
    linarith only [h'']
  have hPlusCap := periodicH3BandEnergy_relative_tilt_of_hit hHit hCap (j + 1) (by omega)
  change (periodicDyadicScale (j + 1) / a) ^ θ *
    (periodicDyadicScale (j + 1) ^ (6 : ℕ) * E (j + 1)) ≤ a ^ (6 : ℕ) * E j at hPlusCap
  rw [hPlus, mul_div_cancel_right₀ 2 ha.ne'] at hPlusCap
  have hTiltPlus : 1 ≤ (2 : ℝ) ^ θ := Real.one_le_rpow (by norm_num) hθ₀
  have hAbove : E (j + 1) ≤ E j := by
    apply le_of_mul_le_mul_left _ (pow_pos ha 6)
    calc
      a ^ (6 : ℕ) * E (j + 1) ≤ (2 * a) ^ (6 : ℕ) * E (j + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (by linarith only [ha]) 6) (hE _)
      _ = 1 * ((2 * a) ^ (6 : ℕ) * E (j + 1)) := (one_mul _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right hTiltPlus (mul_nonneg (by positivity) (hE _))).trans hPlusCap
  let U := periodicDyadicBandModes (j - 1) ∪ periodicDyadicBandModes j
  calc
    _ ≤ ∑ n ∈ U ∪ periodicDyadicBandModes (j + 1), velocityModeEnergy w n :=
      Finset.sum_le_sum_of_subset_of_nonneg (periodicTiltedLowStrainModes_subset_neighboringBands hL)
        (fun n _ _ => velocityModeEnergy_nonneg w n)
    _ ≤ (∑ n ∈ U, velocityModeEnergy w n) + E (j + 1) :=
      sum_nonneg_union_le w U (periodicDyadicBandModes (j + 1))
    _ ≤ (E (j - 1) + E j) + E (j + 1) :=
      add_le_add (sum_nonneg_union_le w (periodicDyadicBandModes (j - 1)) (periodicDyadicBandModes j)) le_rfl
    _ ≤ _ := by linarith only [hBelow, hAbove]

/-- Every frequency in the low-strain work falls within the three
    neighboring energy caps above the lower edge of the tilted frontier. -/
theorem sum_velocityModeEnergy_periodicTiltedLowStrainModes_le
    {u : Velocity} {t θ b L : ℝ} {K j : ℤ} (hj : K < j) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hL : 2 * L ≤ periodicDyadicScale j)
    (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hCap : ∀ k ≥ K, periodicTiltedH3BandEnergy u θ K k t ≤ b) :
    (∑ n ∈ periodicTiltedLowStrainModes (periodicDyadicScale j) L,
        velocityModeEnergy (fun x => u (x, t)) n) ≤
      130 * ∑ n ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, t)) n :=
  sum_velocityModeEnergy_periodicTiltedLowStrainModes_le_of_lowerCap hj.le hθ₀ hθ₁ hL hHit hCap
    (hCap (j - 1) (by omega))

/-- The signed strain part of the tilted first-crossing split, before any
    further restriction of the high input. -/
noncomputable def periodicTiltedLowStrainWork (u : Velocity) (t L : ℝ) (j : ℤ) : ℝ :=
  let a := periodicDyadicScale j
  let O := periodicDyadicBandModes j
  let D := annularCutoffModes (8 * a)
  let low := annularCutoffVelocityModes L u t
  let high := annularCutoffVelocityModes (8 * a) u t - low
  let v (n : WaveVector) := if n ∈ O then velocityFourierCoeff (fun x => u (x, t)) n else 0
  Neg.neg (periodicConvectionWork D high low v).re

set_option maxHeartbeats 1400000 in
/-- The signed low-strain branch gives a pointwise derivative of the same
    physical low-frequency velocity, or forces a strict excess in the
    first shell below the tilted frontier. -/
theorem SolvesOn.exists_pointwise_lowStrain_of_tiltedCrossing
    {T ν t θ b L : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (ht : t ∈ Ico 0 T) {K j : ℤ} (hj : K ≤ j) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hL : 0 ≤ L) (hLow : 2 * L ≤ periodicDyadicScale j) (hb : 0 < b)
    (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hCap : ∀ k ≥ K, periodicTiltedH3BandEnergy u θ K k t ≤ b)
    (hCharge : (ν / 6) * (periodicDyadicScale j ^ 2 * ∑ n ∈ periodicDyadicBandModes j,
      velocityModeEnergy (fun x => u (x, t)) n) ≤ periodicTiltedLowStrainWork u t L j)
    (corner : Space) :
    (j = K ∧ b < periodicTiltedH3BandEnergy u θ K (j - 1) t) ∨
      ∃ x ∈ periodicCell corner, (ν / 432) * periodicDyadicScale j ^ 2 ≤
        ‖fderiv ℝ (periodicLowFrequencyVelocity L (fun y => u (y, t))) x‖ := by
  by_cases hOverflow : b < periodicTiltedH3BandEnergy u θ K (j - 1) t
  · have hEdge : j = K := le_antisymm (by
      by_contra! h
      exact hOverflow.not_ge (hCap (j - 1) (by omega))) hj
    exact Or.inl ⟨hEdge, hOverflow⟩
  right
  let a := periodicDyadicScale j
  let w (x : Space) := u (x, t)
  let e := ∑ n ∈ periodicDyadicBandModes j, velocityModeEnergy w n
  let E := ∑ n ∈ periodicTiltedLowStrainModes a L, velocityModeEnergy w n
  let A := (ν / 432) * a ^ 2
  have ha : 0 < a := periodicDyadicScale_pos j
  have hA : 0 < A := by dsimp only [A]; positivity
  have hE : E ≤ 130 * e := sum_velocityModeEnergy_periodicTiltedLowStrainModes_le_of_lowerCap
    hj hθ₀ hθ₁ hLow hHit hCap (le_of_not_gt hOverflow)
  have he₀ : 0 ≤ e := Finset.sum_nonneg fun n _ => velocityModeEnergy_nonneg w n
  have he : 0 < e := by
    by_contra! he
    have hz : e = 0 := le_antisymm he he₀
    change (a / periodicDyadicScale K) ^ θ * (a ^ (6 : ℕ) * e) = b at hHit
    rw [hz, mul_zero, mul_zero] at hHit
    exact hb.ne' hHit.symm
  have hProd : Real.sqrt E * Real.sqrt e ≤ 12 * e := by
    calc
      _ ≤ Real.sqrt (12 ^ 2 * e) * Real.sqrt e :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hE.trans (by linarith only [he₀])))
          (Real.sqrt_nonneg _)
      _ = 12 * e := by
        rw [Real.sqrt_mul (sq_nonneg (12 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12),
          mul_assoc, ← pow_two, Real.sq_sqrt he₀]
  by_contra! hSmall
  have hWork := abs_periodicTiltedLowStrainWork_le hL hLow (hu.smoothPeriodicSolenoidal_slice ht)
    corner hA.le (fun x hx => (hSmall x hx).le)
  dsimp only [periodicTiltedLowStrainWork] at hCharge
  dsimp only at hWork
  have h := hCharge.trans ((neg_le_abs _).trans (hWork.trans
    (mul_le_mul_of_nonneg_left hProd (by positivity))))
  change (ν / 6) * (a ^ 2 * e) ≤ 3 * ((ν / 432) * a ^ 2) * (12 * e) at h
  have hpos : 0 < ν * (a ^ 2 * e) := mul_pos hν (mul_pos (pow_pos ha 2) he)
  nlinarith only [h, hpos]

/-- With the lower neighbor included in the regular reset, a strict
    excess at the edge yields that neighbor's earlier first crossing
    on the same physical prefix. -/
theorem SolvesOn.exists_earlier_lowerHit_or_pointwise_lowStrain
    {T ν r t θ b L : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrt : r < t) (ht : t ∈ Ioo 0 T)
    {K j : ℤ} (hj : K ≤ j) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hL : 0 ≤ L) (hLow : 2 * L ≤ periodicDyadicScale j)
    (hb : 0 < b) (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hCap : ∀ k ≥ K, periodicTiltedH3BandEnergy u θ K k t ≤ b)
    (hReset : j = K → periodicTiltedH3BandEnergy u θ K (j - 1) r < b)
    (hCharge : (ν / 6) * (periodicDyadicScale j ^ 2 * ∑ n ∈ periodicDyadicBandModes j,
      velocityModeEnergy (fun x => u (x, t)) n) ≤ periodicTiltedLowStrainWork u t L j)
    (corner : Space) :
    (j = K ∧ ∃ q ∈ Ioo r t, periodicTiltedH3BandEnergy u θ K (j - 1) q = b ∧
      ∀ s ∈ Ico r q, periodicTiltedH3BandEnergy u θ K (j - 1) s < b) ∨
      ∃ x ∈ periodicCell corner, (ν / 432) * periodicDyadicScale j ^ 2 ≤
        ‖fderiv ℝ (periodicLowFrequencyVelocity L (fun y => u (y, t))) x‖ := by
  rcases hu.exists_pointwise_lowStrain_of_tiltedCrossing hν ⟨ht.1.le, ht.2⟩ hj hθ₀ hθ₁ hL hLow hb hHit hCap hCharge corner with
    ⟨hEdge, hEnd⟩ | hStrain
  · left
    have hcont : ContinuousOn (periodicTiltedH3BandEnergy u θ K (j - 1)) (Icc 0 t) := by
      apply continuousOn_const.mul
      apply continuousOn_const.mul
      apply continuousOn_finset_sum _
      intro k _
      apply continuousOn_finset_sum _
      intro i _
      exact (((continuous_apply i).comp_continuousOn (hu.continuousOn_velocityFourierCoeff ht.2 k)).norm).pow 2
    obtain ⟨q, hq, hqhit, hEarlier⟩ := exists_first_crossing hrt.le
      (hcont.mono (Icc_subset_Icc_left hr)) (hReset hEdge) hEnd.le
    refine ⟨hEdge, q, ⟨hq.1, lt_of_le_of_ne hq.2 ?_⟩, hqhit, hEarlier⟩
    intro he
    exact hEnd.ne (he ▸ hqhit).symm
  · exact Or.inr hStrain

#print axioms sum_velocityModeEnergy_periodicTiltedLowStrainModes_le
#print axioms SolvesOn.exists_pointwise_lowStrain_of_tiltedCrossing
#print axioms SolvesOn.exists_earlier_lowerHit_or_pointwise_lowStrain

end NavierStokes
