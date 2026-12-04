import MetricWeakThreeWorkCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- A bounded physical test and a decaying projected adjoint give the
    three-work crossing with its quantitative window. -/
theorem exists_projected_threeWork_crossing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b κ frontier cap C₀ : ℝ} (hab : a < b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hC₀ : 0 < C₀)
    (L : H →L[ℝ] H) (hL : ‖L‖ ≤ 1) (U z : ℝ → H)
    (hc : ContinuousOn (fun t => ⟪U t, L (z t)⟫_ℝ) (Icc a b))
    (hU : ∀ t ∈ Icc a b, ‖U t‖ ≤ cap)
    (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ C₀ * Real.exp (-κ * (b - t)))
    (hhit : frontier ≤ |⟪U b, L (z b)⟫_ℝ|)
    (high shell leak : ℝ → ℝ)
    (hhigh : IntervalIntegrable high volume a b)
    (hshell : IntervalIntegrable shell volume a b) (hleak : IntervalIntegrable leak volume a b)
    (hbalance : ∀ r ∈ Ioo a b, ⟪U b, L (z b)⟫_ℝ - ⟪U r, L (z r)⟫_ℝ =
      (∫ t in r..b, high t) + (∫ t in r..b, shell t) + ∫ t in r..b, leak t) :
    frontier / 2 ≤ |⟪U a, L (z a)⟫_ℝ| ∨
      ∃ r ∈ Ioo a b, |⟪U r, L (z r)⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc r b, frontier / 2 < |⟪U t, L (z t)⟫_ℝ|) ∧
        b - r ≤ Real.log (2 * (cap * C₀) / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in r..b, high t| ∨
          frontier / 8 ≤ |∫ t in r..b, shell t| ∨ frontier / 8 ≤ |∫ t in r..b, leak t|) := by
  let c (t : ℝ) := ⟪U t, L (z t)⟫_ℝ
  have hdecayC (t : ℝ) (ht : t ∈ Icc a b) : ‖c t‖ ≤ (cap * C₀) * Real.exp (-κ * (b - t)) := by
    have hLt : ‖L (z t)‖ ≤ ‖z t‖ := by simpa only [one_mul] using L.le_of_opNorm_le hL (z t)
    have h := (abs_real_inner_le_norm (U t) (L (z t))).trans
      (mul_le_mul (hU t ht) (hLt.trans (hdecay t ht)) (norm_nonneg _) hcap.le)
    simpa only [c, Real.norm_eq_abs, mul_assoc] using h
  have hsum (r : ℝ) (hr : r ∈ Ioo a b) : c b - c r = ∫ t in r..b, high t + (shell t + leak t) := by
    have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1.le
    have hi : IntervalIntegrable high volume r b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2.le).mpr
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hhigh).mono_set hsub)
    have hs : IntervalIntegrable shell volume r b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2.le).mpr
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hshell).mono_set hsub)
    have hl : IntervalIntegrable leak volume r b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2.le).mpr
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hleak).mono_set hsub)
    rw [intervalIntegral.integral_add hi (hs.add hl), intervalIntegral.integral_add hs hl]
    simpa only [c, add_assoc] using hbalance r hr
  exact exists_scalar_source_or_two_residual_first_crossing hab hκ hfrontier (mul_pos hcap hC₀)
    c high shell leak hc hdecayC hhit hsum hhigh hshell hleak

end NavierStokes
