import HilbertMildFirstCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A strong finite-section core equation gives the exact mild pairing
    identity against every solution of the terminal adjoint equation. -/
theorem mild_pairing_identity_of_strong_core [CompleteSpace E]
    {a b : ℝ} (A : ℝ → E →L[ℝ] E) {y f : ℝ → E} {N : ℕ}
    (R : Fin N → ℝ → E)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + (f t + ∑ j, R j t)) (Icc a b) t)
    (hf : ContinuousOn f (Icc a b)) (hR : ∀ j, ContinuousOn (R j) (Icc a b))
    (z : ℝ → E)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    {q : ℝ} (haq : a ≤ q) (hqb : q ≤ b) :
    ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ =
      (∫ t in q..b, ⟪f t, z t⟫_ℝ) + ∑ j, ∫ t in q..b, ⟪R j t, z t⟫_ℝ := by
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hI : Icc q b ⊆ Icc a b := Icc_subset_Icc_left haq
  have hf' : IntervalIntegrable (fun t => ⟪f t, z t⟫_ℝ) volume q b :=
    ((hf.inner hzc).mono hI).intervalIntegrable_of_Icc hqb
  have hR' (j : Fin N) : IntervalIntegrable (fun t => ⟪R j t, z t⟫_ℝ) volume q b :=
    (((hR j).inner hzc).mono hI).intervalIntegrable_of_Icc hqb
  have hsum : IntervalIntegrable (fun t => ∑ j, ⟪R j t, z t⟫_ℝ) volume q b := by
    have hfun : (∑ j : Fin N, fun t => ⟪R j t, z t⟫_ℝ) = (fun t => ∑ j, ⟪R j t, z t⟫_ℝ) := by
      funext t
      rw [Finset.sum_apply]
    rw [← hfun]
    exact IntervalIntegrable.sum Finset.univ fun j _ => hR' j
  have h := annular_adjoint_pairing_balance haq hqb A hy hz
    (by simpa only [inner_add_left, sum_inner] using hf'.add hsum)
  simpa only [inner_add_left, sum_inner, intervalIntegral.integral_add hf' hsum,
    intervalIntegral.integral_finset_sum (fun j _ => hR' j)] using h

/-- Strong convergence of endpoint packets and convergence of every
    scalar work pairing pass the finite-section identity to its limit. -/
theorem mild_pairing_identity_of_strong_section_limits {N : ℕ}
    {yb yq zb zq : E} {ynb ynq znb znq : ℕ → E}
    {main : ℝ} {mainN : ℕ → ℝ} {residual : Fin N → ℝ} {residualN : ℕ → Fin N → ℝ}
    (hyb : Tendsto ynb atTop (𝓝 yb)) (hyq : Tendsto ynq atTop (𝓝 yq))
    (hzb : Tendsto znb atTop (𝓝 zb)) (hzq : Tendsto znq atTop (𝓝 zq))
    (hmain : Tendsto mainN atTop (𝓝 main))
    (hresidual : ∀ j, Tendsto (fun n => residualN n j) atTop (𝓝 (residual j)))
    (hsections : ∀ n, ⟪ynb n, znb n⟫_ℝ - ⟪ynq n, znq n⟫_ℝ =
      mainN n + ∑ j, residualN n j) :
    ⟪yb, zb⟫_ℝ - ⟪yq, zq⟫_ℝ = main + ∑ j, residual j := by
  have hleft : Tendsto (fun n => ⟪ynb n, znb n⟫_ℝ - ⟪ynq n, znq n⟫_ℝ)
      atTop (𝓝 (⟪yb, zb⟫_ℝ - ⟪yq, zq⟫_ℝ)) :=
    (hyb.inner hzb).sub (hyq.inner hzq)
  have hsum : Tendsto (fun n => ∑ j, residualN n j) atTop (𝓝 (∑ j, residual j)) :=
    tendsto_finset_sum _ (fun j _ => hresidual j)
  have hright : Tendsto (fun n => mainN n + ∑ j, residualN n j)
      atTop (𝓝 (main + ∑ j, residual j)) := hmain.add hsum
  have hseq : (fun n => ⟪ynb n, znb n⟫_ℝ - ⟪ynq n, znq n⟫_ℝ) =
      (fun n => mainN n + ∑ j, residualN n j) := funext hsections
  rw [hseq] at hleft
  exact tendsto_nhds_unique hleft hright

end NavierStokes
