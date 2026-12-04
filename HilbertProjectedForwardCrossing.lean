import HilbertForwardProjection

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5000000 in
/-- A strong forward equation and its compressed adjoint give the paper's
    fixed-window alternative: reset, projected source, or off-band leakage. -/
theorem projected_forward_fixedWindow_first_crossing
    {a b κ frontier cap C : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hC : 0 < C)
    (P : E →L[ℝ] E) (hPid : ∀ x, P (P x) = P x)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (u f z : ℝ → E) (hf : ContinuousOn f (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (-(A t) (u t) + f t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z
      ((P.comp ((A t).comp P)).adjoint (z t)) (Icc a b) t)
    (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ C * Real.exp (-κ * (b - t)))
    (hsize : ∀ t ∈ Icc a b, ‖P (u t)‖ ≤ cap)
    (hhit : frontier ≤ |⟪P (u b), z b⟫_ℝ|) :
    let leakage (t : ℝ) := -P ((A t) (u t - P (u t)))
    frontier / 2 ≤ |⟪P (u a), z a⟫_ℝ| ∨
      ∃ q ∈ Ioo a b, |⟪P (u q), z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪P (u t), z t⟫_ℝ|) ∧
        b - q ≤ Real.log (2 * (cap * C) / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, ⟪P (f t), z t⟫_ℝ| ∨
          frontier / 4 ≤ |∫ t in q..b, ⟪leakage t, z t⟫_ℝ|) := by
  intro leakage
  let y (t : ℝ) := P (u t)
  let B (t : ℝ) := P.comp ((A t).comp P)
  let main (q : ℝ) := ∫ t in q..b, ⟪P (f t), z t⟫_ℝ
  let work (_j : Fin 1) (q : ℝ) := ∫ t in q..b, ⟪leakage t, z t⟫_ℝ
  have huc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := P.continuous.comp_continuousOn huc
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hfc : ContinuousOn (fun t => P (f t)) (Icc a b) := P.continuous.comp_continuousOn hf
  have hrc : ContinuousOn leakage (Icc a b) := by
    dsimp only [leakage]
    exact (P.continuous.comp_continuousOn (hA.clm_apply (huc.sub hyc))).neg
  have hy := projected_forward_hasDerivWithinAt P hPid A u f hu
  have hbalance (q : ℝ) (hq : q ∈ Ioo a b) :
      ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ = main q + ∑ j, work j q := by
    have hsub : Icc q b ⊆ Icc a b := Icc_subset_Icc_left hq.1.le
    have hm : IntervalIntegrable (fun t => ⟪P (f t), z t⟫_ℝ) volume q b :=
      ((hfc.inner hzc).mono hsub).intervalIntegrable_of_Icc hq.2.le
    have hr : IntervalIntegrable (fun t => ⟪leakage t, z t⟫_ℝ) volume q b :=
      ((hrc.inner hzc).mono hsub).intervalIntegrable_of_Icc hq.2.le
    have hyq (t : ℝ) (ht : t ∈ Icc q b) : HasDerivWithinAt y
        (-(B t) (y t) + (P (f t) + leakage t)) (Icc q b) t :=
      (hy t (hsub ht)).mono hsub
    have hzq (t : ℝ) (ht : t ∈ Icc q b) : HasDerivWithinAt z
        ((B t).adjoint (z t) - 0) (Icc q b) t := by
      simpa only [sub_zero] using (hz t (hsub ht)).mono hsub
    have htotal : IntervalIntegrable (fun t => ⟪P (f t) + leakage t, z t⟫_ℝ) volume q b := by
      simpa only [inner_add_left] using hm.add hr
    have h := annular_inhomogeneous_adjoint_balance hq.2.le B hyq hzq htotal
      (by simpa only [inner_zero_right] using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume q b))
    simp only [inner_zero_right, intervalIntegral.integral_zero, inner_add_left,
      intervalIntegral.integral_add hm hr] at h
    simpa only [main, work, Fin.sum_univ_one] using (by linarith :
      ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ =
        (∫ t in q..b, ⟪P (f t), z t⟫_ℝ) + ∫ t in q..b, ⟪leakage t, z t⟫_ℝ)
  have hcross := mild_first_crossing_of_amplitude_decay hab hκ hfrontier hcap hC
    (by decide : 0 < 1) y z hyc hzc hsize hdecay hhit main work hbalance
  rcases hcross with hreset | ⟨q, hq, hhalf, hafter, hwindow, hcharge⟩
  · exact Or.inl hreset
  · refine Or.inr ⟨q, hq, hhalf, hafter, hwindow, ?_⟩
    rcases hcharge with hmain | ⟨j, hj⟩
    · exact Or.inl hmain
    · exact Or.inr (by simpa only [work, Nat.cast_one, mul_one] using hj)

end NavierStokes
