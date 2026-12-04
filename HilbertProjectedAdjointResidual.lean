import AnnularInhomogeneousAdjoint

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem continuousOn_realAdjoint {J : Set ℝ}
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A J) :
    ContinuousOn (fun t => (A t).adjoint) J :=
  ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA

private theorem norm_realAdjoint_apply_le (A : E →L[ℝ] E) (x : E) :
    ‖A.adjoint x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.adjoint.le_opNorm x
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  exact h

set_option maxHeartbeats 3000000 in
/-- If the terminal adjoint packet is fixed by a bounded projection, its
    discarded component grows at most linearly with backward time. The
    induced projection residual has a quadratic integrated-work bound. -/
theorem projected_adjoint_residual_shortWindow
    {a b C M U : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (P : E →L[ℝ] E) (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (z : ℝ → E) (hz : ∀ t ∈ Icc a b,
      HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hterminal : P (z b) = z b)
    (hA_bound : ∀ t ∈ Icc a b, ‖A t‖ ≤ C)
    (hz_bound : ∀ t ∈ Icc a b, ‖z t‖ ≤ M)
    (y : ℝ → E) (hy_bound : ∀ t ∈ Icc a b, ‖y t‖ ≤ U) :
    let Q := ContinuousLinearMap.id ℝ E - P
    let residual (t : ℝ) := P ((A t).adjoint (z t - P (z t)))
    let B := ‖P‖ * (C * (‖Q‖ * (C * M)))
    (∀ t ∈ Icc a b, ‖z t - P (z t)‖ ≤ ‖Q‖ * ((C * M) * (b - t))) ∧
    (∀ t ∈ Icc a b, ‖residual t‖ ≤ B * (b - t)) ∧
    ∀ q ∈ Icc a b,
      |∫ t in q..b, ⟪y t, residual t⟫_ℝ| ≤ U * B * (b - q) ^ 2 := by
  intro Q residual B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  let d (t : ℝ) := (A t).adjoint (z t)
  have hdc : ContinuousOn d (Icc a b) := (continuousOn_realAdjoint A hA).clm_apply hzc
  have hd_bound (t : ℝ) (ht : t ∈ Icc a b) : ‖d t‖ ≤ C * M := by
    calc
      _ ≤ ‖A t‖ * ‖z t‖ := norm_realAdjoint_apply_le (A t) (z t)
      _ ≤ C * M := mul_le_mul (hA_bound t ht) (hz_bound t ht) (norm_nonneg _) hC
  have hstep (t : ℝ) (ht : t ∈ Icc a b) : ‖z t - z b‖ ≤ (C * M) * (b - t) := by
    have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
    have hcont : ContinuousOn z (uIcc t b) := by
      rw [uIcc_of_le ht.2]
      exact hzc.mono hsub
    have hint : IntervalIntegrable d volume t b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.2]
      exact hdc.mono hsub
    have hFTC : (∫ s in t..b, d s) = z b - z t := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont ?_ hint
      intro s hs
      rw [min_eq_left ht.2, max_eq_right ht.2] at hs
      have hsab : s ∈ Icc a b := ⟨ht.1.trans hs.1.le, hs.2.le⟩
      exact ((hz s hsab).hasDerivAt (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2)).hasDerivWithinAt
    have hnorm : ‖∫ s in t..b, d s‖ ≤ (C * M) * (b - t) := by
      simpa only [abs_of_nonneg (sub_nonneg.mpr ht.2)] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * M) (a := t) (b := b) (f := d) (by
          intro s hs
          rw [uIoc_of_le ht.2] at hs
          exact hd_bound s (hsub (Ioc_subset_Icc_self hs))))
    rw [hFTC, norm_sub_rev] at hnorm
    exact hnorm
  have hdefect (t : ℝ) (ht : t ∈ Icc a b) :
      ‖z t - P (z t)‖ ≤ ‖Q‖ * ((C * M) * (b - t)) := by
    have heq : z t - P (z t) = Q (z t - z b) := by
      simp only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub, hterminal]
      abel
    rw [heq]
    exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hstep t ht) (norm_nonneg _))
  have hres (t : ℝ) (ht : t ∈ Icc a b) : ‖residual t‖ ≤ B * (b - t) := by
    have hbound := (P.le_opNorm ((A t).adjoint (z t - P (z t)))).trans
      (mul_le_mul_of_nonneg_left (norm_realAdjoint_apply_le (A t) (z t - P (z t))) (norm_nonneg _))
    have hbound' := mul_le_mul_of_nonneg_left
      (mul_le_mul (hA_bound t ht) (hdefect t ht) (norm_nonneg _) hC) (norm_nonneg P)
    have h := hbound.trans hbound'
    convert h using 1 <;> dsimp only [B] <;> ring
  refine ⟨hdefect, hres, ?_⟩
  intro q hq
  have hsub : Icc q b ⊆ Icc a b := Icc_subset_Icc_left hq.1
  have hconst (t : ℝ) (ht : t ∈ Icc q b) :
      |⟪y t, residual t⟫_ℝ| ≤ U * B * (b - q) := by
    have ht' := hsub ht
    have hres' : ‖residual t‖ ≤ B * (b - q) :=
      (hres t ht').trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) hB)
    calc
      _ ≤ ‖y t‖ * ‖residual t‖ := abs_real_inner_le_norm (y t) (residual t)
      _ ≤ U * (B * (b - q)) := mul_le_mul (hy_bound t ht') hres' (norm_nonneg _) hU
      _ = U * B * (b - q) := by ring
  have hnorm : ‖∫ t in q..b, ⟪y t, residual t⟫_ℝ‖ ≤ (U * B * (b - q)) * (b - q) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hq.2)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := U * B * (b - q)) (a := q) (b := b)
        (f := fun t => ⟪y t, residual t⟫_ℝ) (by
          intro t ht
          rw [uIoc_of_le hq.2] at ht
          simpa only [Real.norm_eq_abs] using hconst t (Ioc_subset_Icc_self ht)))
  calc
    _ = ‖∫ t in q..b, ⟪y t, residual t⟫_ℝ‖ := (Real.norm_eq_abs _).symm
    _ ≤ (U * B * (b - q)) * (b - q) := hnorm
    _ = U * B * (b - q) ^ 2 := by ring

end NavierStokes
