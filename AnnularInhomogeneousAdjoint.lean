import AnnularAdjoint

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A forced backward adjoint transposes its forcing against the forward
    state into the endpoint pairing and the forward forcing on the same
    interval. -/
theorem annular_inhomogeneous_adjoint_balance [CompleteSpace E] {a b : ℝ}
    (hab : a ≤ b) (A : ℝ → E →L[ℝ] E) {y z f g : ℝ → E}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + f t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t)
    (hf : IntervalIntegrable (fun t => ⟪f t, z t⟫_ℝ) volume a b)
    (hg : IntervalIntegrable (fun t => ⟪y t, g t⟫_ℝ) volume a b) :
    (∫ t in a..b, ⟪y t, g t⟫_ℝ) =
      ⟪y a, z a⟫_ℝ - ⟪y b, z b⟫_ℝ + ∫ t in a..b, ⟪f t, z t⟫_ℝ := by
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hcont : ContinuousOn (fun t => ⟪y t, z t⟫_ℝ) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hyc.inner hzc
  have hbalance : ⟪y b, z b⟫_ℝ - ⟪y a, z a⟫_ℝ =
      ∫ t in a..b, (⟪f t, z t⟫_ℝ - ⟪y t, g t⟫_ℝ) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont (fun t ht => ?_) (hf.sub hg)).symm
    rw [min_eq_left hab, max_eq_right hab] at ht
    have ht₀ : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have h := ((hy t ht₀).inner ℝ (hz t ht₀)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert h.hasDerivWithinAt using 1
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, inner_add_left, inner_neg_left]
    ring
  rw [intervalIntegral.integral_sub hf hg] at hbalance
  linarith

/-- A charged linear forcing produces either a charged reset endpoint or
    a charged forward-source pairing on the same interval. -/
theorem annular_inhomogeneous_adjoint_endpoint_or_source [CompleteSpace E] {a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (A : ℝ → E →L[ℝ] E) {y z f g : ℝ → E}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + f t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t)
    (hterminal : z b = 0)
    (hf : IntervalIntegrable (fun t => ⟪f t, z t⟫_ℝ) volume a b)
    (hg : IntervalIntegrable (fun t => ⟪y t, g t⟫_ℝ) volume a b)
    (hcharge : δ ≤ |∫ t in a..b, ⟪y t, g t⟫_ℝ|) :
    δ / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ δ / 2 ≤ |∫ t in a..b, ⟪f t, z t⟫_ℝ| := by
  have h := annular_inhomogeneous_adjoint_balance hab A hy hz hf hg
  rw [hterminal, inner_zero_right, sub_zero] at h
  rw [h] at hcharge
  have htriangle := abs_add_le ⟪y a, z a⟫_ℝ (∫ t in a..b, ⟪f t, z t⟫_ℝ)
  by_contra! hnot
  linarith

end NavierStokes
