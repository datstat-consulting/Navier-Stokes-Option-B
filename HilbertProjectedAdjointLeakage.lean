import HilbertProjectedForcedCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem orthogonalProjection_inner (P : E →L[ℝ] E) (hP : P.adjoint = P) (x y : E) :
    ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := by
  simpa only [hP] using (ContinuousLinearMap.adjoint_inner_right P x y).symm

/-- The projected-adjoint coupling is exactly the forward off-projection
    leakage paired with the original, unprojected adjoint. -/
theorem projected_adjoint_residual_pairing_eq_forward_leakage
    (P A : E →L[ℝ] E) (hPadj : P.adjoint = P) (y z : E) :
    ⟪y, P (A.adjoint (z - P z))⟫_ℝ =
      ⟪(ContinuousLinearMap.id ℝ E - P) (A (P y)), z⟫_ℝ := by
  let Q := ContinuousLinearMap.id ℝ E - P
  have hQ : Q.adjoint = Q := by
    dsimp only [Q]
    simp only [map_sub, ContinuousLinearMap.adjoint_id, hPadj]
  calc
    _ = ⟪P y, A.adjoint (z - P z)⟫_ℝ :=
      (orthogonalProjection_inner P hPadj y _).symm
    _ = ⟪A (P y), z - P z⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right A (P y) (z - P z)
    _ = ⟪A (P y), Q z⟫_ℝ := rfl
    _ = ⟪Q (A (P y)), z⟫_ℝ := (orthogonalProjection_inner Q hQ _ _).symm

set_option maxHeartbeats 4000000 in
/-- When the forward packet and its listed sources are in the projection
    range, the exact Galerkin mild identity tests all of them against the
    original adjoint and retains the off-projection generator leakage. -/
theorem projected_adjoint_mild_pairing_with_forward_leakage
    {a b : ℝ} {N : ℕ} (hab : a ≤ b)
    (P : E →L[ℝ] E) (hPadj : P.adjoint = P) (hPid : ∀ x, P (P x) = P x)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (z : ℝ → E) (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (y f : ℝ → E) (R : Fin N → ℝ → E)
    (hf : ContinuousOn f (Icc a b)) (hR : ∀ j, ContinuousOn (R j) (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y
      (-(P.comp ((A t).comp P)) (y t) + (f t + ∑ j, R j t)) (Icc a b) t)
    (hyP : ∀ t ∈ Icc a b, P (y t) = y t)
    (hfP : ∀ t ∈ Icc a b, P (f t) = f t)
    (hRP : ∀ j t, t ∈ Icc a b → P (R j t) = R j t) :
    ∀ q ∈ Icc a b,
      ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ =
        (∫ t in q..b, ⟪f t, z t⟫_ℝ) +
          (∑ j, ∫ t in q..b, ⟪R j t, z t⟫_ℝ) +
          ∫ t in q..b, ⟪(ContinuousLinearMap.id ℝ E - P) (A t (P (y t))), z t⟫_ℝ := by
  intro q hq
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hproj (t : ℝ) (ht : t ∈ Icc a b) (v : E) (hv : P v = v) :
      ⟪v, P (z t)⟫_ℝ = ⟪v, z t⟫_ℝ := by
    rw [← orthogonalProjection_inner P hPadj, hv]
  have hmain : (∫ t in q..b, ⟪f t, P (z t)⟫_ℝ) = ∫ t in q..b, ⟪f t, z t⟫_ℝ := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply hproj t ((Icc_subset_Icc_left hq.1) (by simpa only [uIcc_of_le hq.2] using ht))
    exact hfP t ((Icc_subset_Icc_left hq.1) (by simpa only [uIcc_of_le hq.2] using ht))
  have hforward (j : Fin N) : (∫ t in q..b, ⟪R j t, P (z t)⟫_ℝ) =
      ∫ t in q..b, ⟪R j t, z t⟫_ℝ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc a b := (Icc_subset_Icc_left hq.1) (by simpa only [uIcc_of_le hq.2] using ht)
    exact hproj t ht' (R j t) (hRP j t ht')
  have hleak : (∫ t in q..b, ⟪y t, P ((A t).adjoint (z t - P (z t)))⟫_ℝ) =
      ∫ t in q..b, ⟪(ContinuousLinearMap.id ℝ E - P) (A t (P (y t))), z t⟫_ℝ := by
    apply intervalIntegral.integral_congr
    intro t _
    exact projected_adjoint_residual_pairing_eq_forward_leakage P (A t) hPadj (y t) (z t)
  have h := projected_adjoint_mild_pairing_identity hab P hPadj hPid A hA z hz y f R hf hR hy q hq
  simpa only [hproj b hb (y b) (hyP b hb), hproj q hq (y q) (hyP q hq), hmain, hforward, hleak] using h

end NavierStokes
