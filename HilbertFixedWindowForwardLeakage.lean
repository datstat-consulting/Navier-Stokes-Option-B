import HilbertProjectedAdjointLeakage

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5000000 in
/-- The projected crossing can be stated using the original adjoint when
    the forward section and its sources lie in the projection range. The
    additional term is the forward off-projection generator leakage. -/
theorem fixedWindow_first_crossing_with_forward_leakage
    {a b κ frontier cap C : ℝ} {N : ℕ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hC : 0 < C)
    (P : E →L[ℝ] E) (hPadj : P.adjoint = P) (hPid : ∀ x, P (P x) = P x) (hPnorm : ‖P‖ ≤ 1)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (z : ℝ → E) (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ C * Real.exp (-κ * (b - t)))
    (y f : ℝ → E) (R : Fin N → ℝ → E)
    (hf : ContinuousOn f (Icc a b)) (hR : ∀ j, ContinuousOn (R j) (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y
      (-(P.comp ((A t).comp P)) (y t) + (f t + ∑ j, R j t)) (Icc a b) t)
    (hyP : ∀ t ∈ Icc a b, P (y t) = y t)
    (hfP : ∀ t ∈ Icc a b, P (f t) = f t)
    (hRP : ∀ j t, t ∈ Icc a b → P (R j t) = R j t)
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap) (hhit : frontier ≤ |⟪y b, z b⟫_ℝ|) :
    frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨
      ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧
        b - q ≤ Real.log (2 * (cap * C) / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| ∨
          (∃ j, frontier / (4 * (N + 1 : ℝ)) ≤ |∫ t in q..b, ⟪R j t, z t⟫_ℝ|) ∨
          frontier / (4 * (N + 1 : ℝ)) ≤
            |∫ t in q..b, ⟪(ContinuousLinearMap.id ℝ E - P) (A t (P (y t))), z t⟫_ℝ|) := by
  have hproj (v s : E) (hv : P v = v) : ⟪v, P s⟫_ℝ = ⟪v, s⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right P v s
    rw [hPadj, hv] at h
    exact h
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hhit' : frontier ≤ |⟪y b, P (z b)⟫_ℝ| := by
    simpa only [hproj (y b) (z b) (hyP b hb)] using hhit
  have hcross := projected_adjoint_fixedWindow_first_crossing hab hκ hfrontier hcap hC
    P hPadj hPid hPnorm A hA z hz hdecay y f R hf hR hy hsize hhit'
  rcases hcross with hreset | ⟨q, hq, hhalf, hafter, hwindow, hcharged⟩
  · left
    simpa only [hproj (y a) (z a) (hyP a ha)] using hreset
  · have hq' : q ∈ Icc a b := ⟨hq.1.le, hq.2.le⟩
    have hhalf' : |⟪y q, z q⟫_ℝ| = frontier / 2 := by
      simpa only [hproj (y q) (z q) (hyP q hq')] using hhalf
    have hafter' : ∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ| := by
      intro t ht
      have ht' : t ∈ Icc a b := ⟨hq.1.le.trans ht.1.le, ht.2⟩
      simpa only [hproj (y t) (z t) (hyP t ht')] using hafter t ht
    have hmain : (∫ t in q..b, ⟪f t, P (z t)⟫_ℝ) = ∫ t in q..b, ⟪f t, z t⟫_ℝ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc a b := (Icc_subset_Icc_left hq'.1) (by simpa only [uIcc_of_le hq'.2] using ht)
      exact hproj (f t) (z t) (hfP t ht')
    have hforward (j : Fin N) : (∫ t in q..b, ⟪R j t, P (z t)⟫_ℝ) =
        ∫ t in q..b, ⟪R j t, z t⟫_ℝ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc a b := (Icc_subset_Icc_left hq'.1) (by simpa only [uIcc_of_le hq'.2] using ht)
      exact hproj (R j t) (z t) (hRP j t ht')
    have hleak : (∫ t in q..b, ⟪y t, P ((A t).adjoint (z t - P (z t)))⟫_ℝ) =
        ∫ t in q..b, ⟪(ContinuousLinearMap.id ℝ E - P) (A t (P (y t))), z t⟫_ℝ := by
      apply intervalIntegral.integral_congr
      intro t _
      exact projected_adjoint_residual_pairing_eq_forward_leakage P (A t) hPadj (y t) (z t)
    refine Or.inr ⟨q, hq, hhalf', hafter', hwindow, ?_⟩
    simpa only [hmain, hforward, hleak] using hcharged

end NavierStokes
