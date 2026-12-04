import HilbertAmplitudeCrossing
import HilbertMildFirstCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- A decaying scalar adjoint pairing whose change splits into source and
    leakage has a last half-frontier crossing that detects one of them. -/
theorem exists_scalar_source_or_leakage_first_crossing
    {a b κ frontier cap : ℝ} (hab : a < b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (c source leakage : ℝ → ℝ) (hc : ContinuousOn c (Icc a b))
    (hdecay : ∀ t ∈ Icc a b, ‖c t‖ ≤ cap * Real.exp (-κ * (b - t)))
    (hhit : frontier ≤ |c b|)
    (hbalance : ∀ q ∈ Ioo a b, c b - c q = ∫ t in q..b, source t + leakage t)
    (hsource : IntervalIntegrable source volume a b)
    (hleakage : IntervalIntegrable leakage volume a b) :
    frontier / 2 ≤ |c a| ∨
      ∃ q ∈ Ioo a b, |c q| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |c t|) ∧
        b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, source t| ∨
          frontier / 4 ≤ |∫ t in q..b, leakage t|) := by
  by_cases hreset : frontier / 2 ≤ |c a|
  · exact Or.inl hreset
  have hscalar (x : ℝ) : ⟪(1 : ℝ), x⟫_ℝ = x := by
    simpa only [smul_eq_mul, mul_one, real_inner_self_eq_norm_sq, norm_one, one_pow] using
      (real_inner_smul_right (1 : ℝ) (1 : ℝ) x)
  have hcross := exists_last_annular_adjoint_half_crossing_with_amplitude hab.le hκ hfrontier
    (show (0 : ℝ) < 1 by norm_num) hcap (y := fun _ => (1 : ℝ)) (z := c)
    continuousOn_const hc (fun _ _ => by norm_num) hdecay
    (by simpa only [hscalar] using (lt_of_not_ge hreset))
    (by simpa only [hscalar] using hhit)
  obtain ⟨q, hq, hhalf, hafter, hwindow⟩ := hcross
  have hhalf' : |c q| = frontier / 2 := by simpa only [hscalar] using hhalf
  have hafter' : ∀ t ∈ Ioc q b, frontier / 2 < |c t| := by
    intro t ht
    simpa only [hscalar] using hafter t ht
  have hi : IntervalIntegrable source volume q b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hq.2.le).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hsource).mono_set
        (Icc_subset_Icc_left hq.1.le))
  have hj : IntervalIntegrable leakage volume q b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hq.2.le).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hleakage).mono_set
        (Icc_subset_Icc_left hq.1.le))
  have hsplit : c b - c q = (∫ t in q..b, source t) + ∫ t in q..b, leakage t := by
    rw [hbalance q hq, intervalIntegral.integral_add hi hj]
  have hdet := mild_pairing_forcing_or_residual (N := 1) (by decide) hhalf' hhit
    (fun _ => ∫ t in q..b, leakage t) (by simpa using hsplit)
  refine Or.inr ⟨q, hq, hhalf', hafter', ?_, ?_⟩
  · simpa only [one_mul] using hwindow
  · rcases hdet with h | ⟨j, hj⟩
    · exact Or.inl h
    · right
      simpa only [Nat.cast_one, mul_one] using hj

end NavierStokes
