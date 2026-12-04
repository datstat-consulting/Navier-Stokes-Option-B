import DiffuseRegeneration

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- A charged whole-bundle pairing has a norming parent before a positive
    terminal gap. The test space is the fixed finite packet space, and the
    estimate uses the full pairing rather than a selected component. -/
theorem exists_wholeBundle_parent_before_terminal_gap
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b S d C cap gap : ℝ} (hab : a ≤ b) (hS : 0 < S) (hwidth : b - a ≤ S)
    (hd : 0 < d) (hC : 0 < C) (hcap : 0 < cap) (hgap : 0 < gap)
    (hgapCharge : gap ≤ d / (8 * C * cap ^ 2))
    (y : ℝ → E) (q : ℝ → F) (hq : IntervalIntegrable q volume a b)
    (hbound : ∀ t ∈ Icc a b, ‖q t‖ ≤ C * ‖y t‖ ^ 2)
    (hcapY : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap)
    (hcharge : d ≤ ‖∫ t in a..b, q t‖) :
    ∃ t ∈ Icc a (b - gap), ∃ φ : E, ‖φ‖ = 1 ∧
      ⟪y t, φ⟫_ℝ = ‖y t‖ ∧ Real.sqrt (d / (4 * C * S)) ≤ ‖y t‖ := by
  let K := C * cap ^ 2
  have hK : 0 < K := by dsimp only [K]; positivity
  have hqK (t : ℝ) (ht : t ∈ Icc a b) : ‖q t‖ ≤ K := by
    calc
      _ ≤ C * ‖y t‖ ^ 2 := hbound t ht
      _ ≤ C * cap ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hcapY t ht) 2) hC.le
  have hwhole : ‖∫ t in a..b, q t‖ ≤ K * (b - a) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) (a := a) (b := b) (f := q) (by
        intro t ht
        rw [uIoc_of_le hab] at ht
        exact hqK t (Ioc_subset_Icc_self ht)))
  have hgapK : K * gap ≤ d / 8 := by
    dsimp only [K]
    have h := (le_div_iff₀ (by positivity : 0 < 8 * C * cap ^ 2)).mp hgapCharge
    nlinarith only [h]
  have hearly : a < b - gap := by
    have hwhole' := hcharge.trans hwhole
    have hmul : K * gap < K * (b - a) := hgapK.trans_lt (by linarith only [hwhole', hd])
    have hlen : gap < b - a := lt_of_mul_lt_mul_left hmul hK.le
    linarith only [hlen]
  let t₀ := b - gap
  have hat₀ : a ≤ t₀ := hearly.le
  have ht₀b : t₀ ≤ b := by dsimp only [t₀]; linarith
  have hqI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hq
  have hqearly : IntervalIntegrable q volume a t₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat₀).mpr (hqI.mono_set (Ioc_subset_Ioc_right ht₀b))
  have hqlate : IntervalIntegrable q volume t₀ b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀b).mpr (hqI.mono_set (Ioc_subset_Ioc_left hat₀))
  have hlate : ‖∫ t in t₀..b, q t‖ ≤ d / 8 := by
    refine (show ‖∫ t in t₀..b, q t‖ ≤ K * (b - t₀) from ?_).trans ?_
    · simpa only [abs_of_nonneg (sub_nonneg.mpr ht₀b)] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) (a := t₀) (b := b) (f := q) (by
          intro t ht
          rw [uIoc_of_le ht₀b] at ht
          exact hqK t ⟨hearly.le.trans ht.1.le, ht.2⟩))
    · dsimp only [t₀]
      simpa only [sub_sub_cancel] using hgapK
  let A := Real.sqrt (d / (4 * C * S))
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos hd (by positivity))
  have hA₂ : A ^ 2 = d / (4 * C * S) := Real.sq_sqrt (by positivity)
  have hpoint : ∃ t ∈ Icc a t₀, A ≤ ‖y t‖ := by
    by_contra! hsmall
    have hqsmall (t : ℝ) (ht : t ∈ Icc a t₀) : ‖q t‖ ≤ d / (4 * S) := by
      calc
        _ ≤ C * ‖y t‖ ^ 2 := hbound t ⟨ht.1, ht.2.trans ht₀b⟩
        _ ≤ C * A ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hsmall t ht).le 2) hC.le
        _ = d / (4 * S) := by rw [hA₂]; field_simp [hC.ne', hS.ne']
    have hqearlyBound : ‖∫ t in a..t₀, q t‖ ≤ (d / (4 * S)) * (t₀ - a) := by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hat₀)] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := d / (4 * S)) (a := a) (b := t₀) (f := q) (by
          intro t ht
          rw [uIoc_of_le hearly.le] at ht
          exact hqsmall t (Ioc_subset_Icc_self ht)))
    have hearlyBound : ‖∫ t in a..t₀, q t‖ ≤ d / 4 := by
      refine hqearlyBound.trans ?_
      have hcoeff : 0 ≤ d / (4 * S) := by positivity
      calc
        _ ≤ (d / (4 * S)) * S := mul_le_mul_of_nonneg_left
          (by dsimp only [t₀]; linarith only [hwidth, hgap]) hcoeff
        _ = d / 4 := by field_simp [hS.ne']
    have hsplit : (∫ t in a..b, q t) = (∫ t in a..t₀, q t) + (∫ t in t₀..b, q t) :=
      (intervalIntegral.integral_add_adjacent_intervals hqearly hqlate).symm
    have hsum : ‖∫ t in a..b, q t‖ ≤ d / 4 + d / 8 := by
      rw [hsplit]
      exact (norm_add_le (∫ t in a..t₀, q t) (∫ t in t₀..b, q t)).trans (add_le_add hearlyBound hlate)
    linarith only [hcharge, hsum, hd]
  obtain ⟨t, ht, htA⟩ := hpoint
  have hynorm : 0 < ‖y t‖ := hA.trans_le htA
  let φ : E := (‖y t‖)⁻¹ • y t
  have hφnorm : ‖φ‖ = 1 := by
    simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hynorm.le)]
    exact inv_mul_cancel₀ hynorm.ne'
  have hpair : ⟪y t, φ⟫_ℝ = ‖y t‖ := by
    rw [show φ = (‖y t‖)⁻¹ • y t from rfl, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hynorm.ne']
  exact ⟨t, ht, φ, hφnorm, hpair, htA⟩

end NavierStokes
