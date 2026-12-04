import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace NavierStokes

private theorem norm_adjoint_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (x : H) :
    ‖A.adjoint x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa only [ContinuousLinearMap.adjoint.norm_map] using A.adjoint.le_opNorm x

/-- The corrected adjoint generator is uniformly bounded by its diffusion,
    frame projection, stretch, and drift operator bounds. -/
theorem norm_correctedAdjointGenerator_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B D P L G S T : H →L[ℝ] H) {d g s t : ℝ}
    (hd : 0 ≤ d) (hg : 0 ≤ g) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : ‖D‖ ≤ d) (hP : ‖P‖ ≤ 1) (hL : ‖L‖ ≤ 1)
    (hG : ‖G‖ ≤ g) (hS : ‖S‖ ≤ s) (hT : ‖T‖ ≤ t)
    (hformula : ∀ v, B.adjoint v = D v + P (L
      (G.adjoint (T.adjoint (L (P v)) - S.adjoint (L (P v)))))) :
    ‖B‖ ≤ d + g * (t + s) := by
  have hB : ‖B.adjoint‖ ≤ d + g * (t + s) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let y := L (P v)
    have hp : ‖P v‖ ≤ ‖v‖ := by
      simpa only [one_mul] using P.le_of_opNorm_le hP v
    have hy : ‖y‖ ≤ ‖v‖ := by
      have h : ‖y‖ ≤ ‖P v‖ := by
        simpa only [y, one_mul] using L.le_of_opNorm_le hL (P v)
      exact h.trans hp
    have ht' : ‖T.adjoint y‖ ≤ t * ‖v‖ :=
      (norm_adjoint_apply_le T y).trans (mul_le_mul hT hy (norm_nonneg _) ht)
    have hs' : ‖S.adjoint y‖ ≤ s * ‖v‖ :=
      (norm_adjoint_apply_le S y).trans (mul_le_mul hS hy (norm_nonneg _) hs)
    have hdiff : ‖T.adjoint y - S.adjoint y‖ ≤ (t + s) * ‖v‖ := by
      calc
        _ ≤ ‖T.adjoint y‖ + ‖S.adjoint y‖ := norm_sub_le _ _
        _ ≤ t * ‖v‖ + s * ‖v‖ := add_le_add ht' hs'
        _ = _ := by ring
    have hinner : ‖G.adjoint (T.adjoint y - S.adjoint y)‖ ≤ g * ((t + s) * ‖v‖) :=
      (norm_adjoint_apply_le G _).trans (mul_le_mul hG hdiff (norm_nonneg _) hg)
    have hout (x : H) : ‖P (L x)‖ ≤ ‖x‖ := by
      have h₁ : ‖P (L x)‖ ≤ ‖L x‖ := by
        simpa only [one_mul] using P.le_of_opNorm_le hP (L x)
      have h₂ : ‖L x‖ ≤ ‖x‖ := by
        simpa only [one_mul] using L.le_of_opNorm_le hL x
      exact h₁.trans h₂
    rw [hformula v]
    calc
      _ ≤ ‖D v‖ + ‖P (L (G.adjoint (T.adjoint y - S.adjoint y)))‖ := norm_add_le _ _
      _ ≤ d * ‖v‖ + g * ((t + s) * ‖v‖) :=
        add_le_add (D.le_of_opNorm_le hD v) ((hout _).trans hinner)
      _ = (d + g * (t + s)) * ‖v‖ := by ring
  simpa only [ContinuousLinearMap.adjoint.norm_map] using hB

end NavierStokes
