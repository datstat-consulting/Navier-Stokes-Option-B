import DiffuseRegeneration

open MeasureTheory Set

namespace NavierStokes

private theorem norm_bilinear_apply_le {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : H →L[ℝ] H →L[ℝ] F) (x y : H) :
    ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  exact ((B x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y))

set_option maxHeartbeats 3000000 in
/-- A common approximation tolerance preserves the full bilinear pairing
    under finite-rank compression, including time-windowed tests. -/
theorem finiteRank_preserves_wholeBundle_charge
    {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b S d C cap ε : ℝ} (hab : a ≤ b) (hS : 0 < S) (hwidth : b - a ≤ S)
    (hd : 0 < d) (hC : 0 < C) (hcap : 0 ≤ cap) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hεbudget : ε ≤ d / (8 * C * S * (2 * cap + 1)))
    (B : ℝ → H →L[ℝ] H →L[ℝ] F) (y projected : ℝ → H)
    (hB : ∀ t ∈ Icc a b, ‖B t‖ ≤ C)
    (hy : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap)
    (happrox : ∀ t ∈ Icc a b, ‖y t - projected t‖ ≤ ε)
    (hfull : IntervalIntegrable (fun t => B t (y t) (y t)) volume a b)
    (hprojected : IntervalIntegrable (fun t => B t (projected t) (projected t)) volume a b)
    (hcharge : 2 * d ≤ ‖∫ t in a..b, B t (y t) (y t)‖) :
    15 * d / 8 ≤ ‖∫ t in a..b, B t (projected t) (projected t)‖ := by
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ‖B t (y t) (y t) - B t (projected t) (projected t)‖ ≤ C * (2 * cap * ε + ε ^ 2) := by
    let R := y t - projected t
    have hR : ‖R‖ ≤ ε := happrox t ht
    have hproj : ‖projected t‖ ≤ cap + ε := by
      calc
        _ = ‖y t - R‖ := by dsimp only [R]; rw [sub_sub_cancel]
        _ ≤ ‖y t‖ + ‖R‖ := norm_sub_le _ _
        _ ≤ cap + ε := add_le_add (hy t ht) hR
    have hfirst : ‖B t R (y t)‖ ≤ C * ε * cap := by
      calc
        _ ≤ ‖B t‖ * ‖R‖ * ‖y t‖ := norm_bilinear_apply_le _ _ _
        _ ≤ C * ε * cap := mul_le_mul
          (mul_le_mul (hB t ht) hR (norm_nonneg R) hC.le) (hy t ht)
          (norm_nonneg (y t)) (mul_nonneg hC.le hε)
    have hsecond : ‖B t (projected t) R‖ ≤ C * (cap + ε) * ε := by
      calc
        _ ≤ ‖B t‖ * ‖projected t‖ * ‖R‖ := norm_bilinear_apply_le _ _ _
        _ ≤ C * (cap + ε) * ε := mul_le_mul
          (mul_le_mul (hB t ht) hproj (norm_nonneg (projected t)) hC.le) hR
          (norm_nonneg R) (mul_nonneg hC.le (add_nonneg hcap hε))
    have heq : B t (y t) (y t) - B t (projected t) (projected t) =
        B t R (y t) + B t (projected t) R := by
      dsimp only [R]
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      abel
    rw [heq]
    calc
      _ ≤ ‖B t R (y t)‖ + ‖B t (projected t) R‖ := norm_add_le _ _
      _ ≤ C * ε * cap + C * (cap + ε) * ε := add_le_add hfirst hsecond
      _ = C * (2 * cap * ε + ε ^ 2) := by ring
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [hε, hεone]
  have hbudget : C * S * (2 * cap * ε + ε ^ 2) ≤ d / 8 := by
    have hden : 0 < 8 * C * S * (2 * cap + 1) := by positivity
    have hsmall := (le_div_iff₀ hden).mp hεbudget
    have hquad : 2 * cap * ε + ε ^ 2 ≤ (2 * cap + 1) * ε := by nlinarith only [hεsq]
    have hscale := mul_le_mul_of_nonneg_left hquad (mul_nonneg hC.le hS.le)
    nlinarith only [hsmall, hscale]
  have hdiff : ‖(∫ t in a..b, B t (y t) (y t)) -
      (∫ t in a..b, B t (projected t) (projected t))‖ ≤ d / 8 := by
    rw [← intervalIntegral.integral_sub hfull hprojected]
    refine (show ‖∫ t in a..b, (B t (y t) (y t) - B t (projected t) (projected t))‖ ≤
        C * (2 * cap * ε + ε ^ 2) * (b - a) from ?_).trans ?_
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * (2 * cap * ε + ε ^ 2)) (a := a) (b := b) (by
          intro t ht
          rw [uIoc_of_le hab] at ht
          exact hpoint t (Ioc_subset_Icc_self ht)))
    · have hfactor : 0 ≤ C * (2 * cap * ε + ε ^ 2) := by positivity
      calc
        _ ≤ C * (2 * cap * ε + ε ^ 2) * S := mul_le_mul_of_nonneg_left hwidth hfactor
        _ = C * S * (2 * cap * ε + ε ^ 2) := by ring
        _ ≤ d / 8 := hbudget
  have htriangle := norm_add_le
    ((∫ t in a..b, B t (y t) (y t)) - (∫ t in a..b, B t (projected t) (projected t)))
    (∫ t in a..b, B t (projected t) (projected t))
  rw [sub_add_cancel] at htriangle
  linarith only [hcharge, hdiff, htriangle]

end NavierStokes
