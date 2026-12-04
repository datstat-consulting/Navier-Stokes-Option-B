import HilbertAmplitudeCrossing
import AnnularInhomogeneousAdjoint

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem continuousOn_realAdjoint {J : Set ℝ}
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A J) :
    ContinuousOn (fun t => (A t).adjoint) J :=
  ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA

/-- Projecting an adjoint trajectory produces the compressed adjoint
    equation together with the exact coupling to its discarded component. -/
theorem projected_adjoint_hasDerivWithinAt
    {J : Set ℝ} (P : E →L[ℝ] E) (hPadj : P.adjoint = P)
    (hPid : ∀ x, P (P x) = P x) (A : ℝ → E →L[ℝ] E)
    (z : ℝ → E) (hz : ∀ t ∈ J, HasDerivWithinAt z ((A t).adjoint (z t)) J t) :
    let B (t : ℝ) := P.comp ((A t).comp P)
    let w (t : ℝ) := P (z t)
    let residual (t : ℝ) := P ((A t).adjoint (z t - w t))
    ∀ t ∈ J, HasDerivWithinAt w ((B t).adjoint (w t) + residual t) J t := by
  intro B w residual t ht
  have hB : (B t).adjoint (w t) = P ((A t).adjoint (w t)) := by
    simp only [B, ContinuousLinearMap.adjoint_comp, hPadj, ContinuousLinearMap.comp_apply, w, hPid]
  have heq : P ((A t).adjoint (z t)) = (B t).adjoint (w t) + residual t := by
    rw [hB]
    dsimp only [residual]
    simp only [map_sub]
    abel
  exact (P.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)).congr_deriv heq

set_option maxHeartbeats 4000000 in
/-- The finite-section mild pairing contains the original forward errors
    and the new projected-adjoint residual as separate exact terms. -/
theorem projected_adjoint_mild_pairing_identity
    {a b : ℝ} {N : ℕ} (hab : a ≤ b)
    (P : E →L[ℝ] E) (hPadj : P.adjoint = P) (hPid : ∀ x, P (P x) = P x)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (z : ℝ → E) (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (y f : ℝ → E) (R : Fin N → ℝ → E)
    (hf : ContinuousOn f (Icc a b)) (hR : ∀ j, ContinuousOn (R j) (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y
      (-(P.comp ((A t).comp P)) (y t) + (f t + ∑ j, R j t)) (Icc a b) t) :
    let w (t : ℝ) := P (z t)
    let residual (t : ℝ) := P ((A t).adjoint (z t - w t))
    ∀ q ∈ Icc a b,
      ⟪y b, w b⟫_ℝ - ⟪y q, w q⟫_ℝ =
        (∫ t in q..b, ⟪f t, w t⟫_ℝ) +
          (∑ j, ∫ t in q..b, ⟪R j t, w t⟫_ℝ) +
          ∫ t in q..b, ⟪y t, residual t⟫_ℝ := by
  intro w residual q hq
  let B (t : ℝ) := P.comp ((A t).comp P)
  have hsub : Icc q b ⊆ Icc a b := Icc_subset_Icc_left hq.1
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hwc : ContinuousOn w (Icc a b) := P.continuous.comp_continuousOn hzc
  have hrc : ContinuousOn residual (Icc a b) := by
    exact P.continuous.comp_continuousOn
      ((continuousOn_realAdjoint A hA).clm_apply (hzc.sub hwc))
  have hw : ∀ t ∈ Icc a b, HasDerivWithinAt w ((B t).adjoint (w t) + residual t) (Icc a b) t :=
    projected_adjoint_hasDerivWithinAt P hPadj hPid A z hz
  have hfI : IntervalIntegrable (fun t => ⟪f t, w t⟫_ℝ) volume q b :=
    ((hf.inner hwc).mono hsub).intervalIntegrable_of_Icc hq.2
  have hRI (j : Fin N) : IntervalIntegrable (fun t => ⟪R j t, w t⟫_ℝ) volume q b :=
    (((hR j).inner hwc).mono hsub).intervalIntegrable_of_Icc hq.2
  have hsumI : IntervalIntegrable (fun t => ∑ j, ⟪R j t, w t⟫_ℝ) volume q b := by
    have hfun : (∑ j : Fin N, fun t => ⟪R j t, w t⟫_ℝ) = (fun t => ∑ j, ⟪R j t, w t⟫_ℝ) := by
      funext t
      rw [Finset.sum_apply]
    rw [← hfun]
    exact IntervalIntegrable.sum Finset.univ fun j _ => hRI j
  have hrI : IntervalIntegrable (fun t => ⟪y t, residual t⟫_ℝ) volume q b :=
    ((hyc.inner hrc).mono hsub).intervalIntegrable_of_Icc hq.2
  have htotal : IntervalIntegrable (fun t => ⟪f t + ∑ j, R j t, w t⟫_ℝ) volume q b := by
    simpa only [inner_add_left, sum_inner] using hfI.add hsumI
  have hyq (t : ℝ) (ht : t ∈ Icc q b) : HasDerivWithinAt y
      (-(B t) (y t) + (f t + ∑ j, R j t)) (Icc q b) t := (hy t (hsub ht)).mono hsub
  have hwq (t : ℝ) (ht : t ∈ Icc q b) : HasDerivWithinAt w
      ((B t).adjoint (w t) - (-residual t)) (Icc q b) t := by
    simpa only [sub_neg_eq_add] using (hw t (hsub ht)).mono hsub
  have hneg : IntervalIntegrable (fun t => ⟪y t, -residual t⟫_ℝ) volume q b := by
    simpa only [inner_neg_right] using hrI.neg
  have h := annular_inhomogeneous_adjoint_balance hq.2 B hyq hwq htotal hneg
  have htotalEq : (∫ t in q..b, ⟪f t + ∑ j, R j t, w t⟫_ℝ) =
      (∫ t in q..b, ⟪f t, w t⟫_ℝ) + ∑ j, ∫ t in q..b, ⟪R j t, w t⟫_ℝ := by
    simp only [inner_add_left, sum_inner, intervalIntegral.integral_add hfI hsumI,
      intervalIntegral.integral_finset_sum (fun j _ => hRI j)]
  simp only [inner_neg_right, intervalIntegral.integral_neg, htotalEq] at h
  linarith

set_option maxHeartbeats 5000000 in
/-- On the paper's last half-frontier window, a strong Galerkin equation
    charges the main source, a forward residual, or the explicitly retained
    projected-adjoint residual. No small-window assumption is used. -/
theorem projected_adjoint_fixedWindow_first_crossing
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
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap) (hhit : frontier ≤ |⟪y b, P (z b)⟫_ℝ|) :
    let w (t : ℝ) := P (z t)
    let residual (t : ℝ) := P ((A t).adjoint (z t - w t))
    frontier / 2 ≤ |⟪y a, w a⟫_ℝ| ∨
      ∃ q ∈ Ioo a b, |⟪y q, w q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, w t⟫_ℝ|) ∧
        b - q ≤ Real.log (2 * (cap * C) / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, ⟪f t, w t⟫_ℝ| ∨
          (∃ j, frontier / (4 * (N + 1 : ℝ)) ≤ |∫ t in q..b, ⟪R j t, w t⟫_ℝ|) ∨
          frontier / (4 * (N + 1 : ℝ)) ≤ |∫ t in q..b, ⟪y t, residual t⟫_ℝ|) := by
  intro w residual
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hwc : ContinuousOn w (Icc a b) := P.continuous.comp_continuousOn
    (fun t ht => (hz t ht).continuousWithinAt)
  have hwd (t : ℝ) (ht : t ∈ Icc a b) : ‖w t‖ ≤ C * Real.exp (-κ * (b - t)) := by
    have h : ‖w t‖ ≤ ‖z t‖ := by simpa only [one_mul] using P.le_of_opNorm_le hPnorm (z t)
    exact h.trans (hdecay t ht)
  let main (q : ℝ) := ∫ t in q..b, ⟪f t, w t⟫_ℝ
  let work (j : Fin (N + 1)) (q : ℝ) : ℝ :=
    Fin.lastCases (∫ t in q..b, ⟪y t, residual t⟫_ℝ)
      (fun i : Fin N => ∫ t in q..b, ⟪R i t, w t⟫_ℝ) j
  have hbalance (q : ℝ) (hq : q ∈ Ioo a b) :
      ⟪y b, w b⟫_ℝ - ⟪y q, w q⟫_ℝ = main q + ∑ j, work j q := by
    have h := projected_adjoint_mild_pairing_identity hab P hPadj hPid A hA z hz y f R hf hR hy q
      ⟨hq.1.le, hq.2.le⟩
    rw [Fin.sum_univ_castSucc]
    simpa only [main, work, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_apply, add_assoc] using h
  have hcross := mild_first_crossing_of_amplitude_decay hab hκ hfrontier hcap hC
    (Nat.zero_lt_succ N) y w hyc hwc hsize hwd hhit main work hbalance
  rcases hcross with hreset | ⟨q, hq, hhalf, hafter, hwindow, hcharged⟩
  · exact Or.inl hreset
  refine Or.inr ⟨q, hq, hhalf, hafter, hwindow, ?_⟩
  rcases hcharged with hmain | ⟨j, hj⟩
  · exact Or.inl hmain
  · right
    refine Fin.lastCases ?_ (fun i => ?_) j hj
    · intro h
      exact Or.inr (by simpa only [work, Fin.lastCases_last, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using h)
    · intro h
      exact Or.inl ⟨i, by simpa only [work, Fin.lastCases_castSucc, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using h⟩

end NavierStokes
