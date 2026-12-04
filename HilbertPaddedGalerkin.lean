import HilbertPaddedProjectionError
import HilbertAdjointStrongGalerkin

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Extend a Galerkin compression by coercive scalar action on its
    complementary space. -/
noncomputable def hilbertPaddedGalerkinOperator (Q A : E →L[ℝ] E) (κ : ℝ) : E →L[ℝ] E :=
  Q.comp (A.comp Q) + κ • (ContinuousLinearMap.id ℝ E - Q)

/-- Orthogonal compression with scalar padding preserves a coercivity
    constant on the whole Hilbert space. -/
theorem hilbertPaddedGalerkinOperator_coercive
    (Q A : E →L[ℝ] E) (κ : ℝ) (hQadj : Q.adjoint = Q)
    (hQidem : ∀ x, Q (Q x) = Q x)
    (hA : ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) (x : E) :
    κ * ‖x‖ ^ 2 ≤ ⟪x, hilbertPaddedGalerkinOperator Q A κ x⟫_ℝ := by
  have hqx : ⟪Q x, Q x⟫_ℝ = ⟪x, Q x⟫_ℝ := by
    calc
      _ = ⟪x, Q.adjoint (Q x)⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right Q x (Q x)).symm
      _ = _ := by rw [hQadj, hQidem]
  have horth : ⟪Q x, x - Q x⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith only [hqx, real_inner_comm x (Q x)]
  have hx : Q x + (x - Q x) = x := by abel
  have hnorm : ‖x‖ ^ 2 = ‖Q x‖ ^ 2 + ‖x - Q x‖ ^ 2 := by
    simpa only [hx, pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Q x) (x - Q x) horth
  have hmain : ⟪x, Q (A (Q x))⟫_ℝ = ⟪Q x, A (Q x)⟫_ℝ := by
    calc
      _ = ⟪x, Q.adjoint (A (Q x))⟫_ℝ := by rw [hQadj]
      _ = _ := ContinuousLinearMap.adjoint_inner_right Q x (A (Q x))
  have hrest : ⟪x, x - Q x⟫_ℝ = ‖x - Q x‖ ^ 2 := by
    calc
      _ = ⟪Q x + (x - Q x), x - Q x⟫_ℝ := by rw [hx]
      _ = _ := by rw [inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq]
  change κ * ‖x‖ ^ 2 ≤ ⟪x, Q (A (Q x)) + κ • (x - Q x)⟫_ℝ
  rw [inner_add_right, real_inner_smul_right, hmain, hrest, hnorm, mul_add]
  exact add_le_add (hA (Q x)) le_rfl

/-- For a self-adjoint projection, the padded-compression adjoint error
    is the expression controlled by the compact-trajectory estimate. -/
theorem hilbertPaddedGalerkinOperator_adjoint_error
    (Q A : E →L[ℝ] E) (κ : ℝ) (hQ : Q.adjoint = Q) (z : E) :
    (A - hilbertPaddedGalerkinOperator Q A κ).adjoint z =
      A.adjoint z - Q (A.adjoint (Q z)) - κ • (z - Q z) := by
  simp only [hilbertPaddedGalerkinOperator, map_sub, map_add, map_smul,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id, hQ,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  abel

/-- The padded compression has vanishing adjoint error on a continuous
    detector trajectory when its projections converge strongly. -/
theorem tendstoUniformlyOn_paddedGalerkin_adjoint_error
    {a b : ℝ} (Q : ℕ → E →L[ℝ] E) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ z, Tendsto (fun n => Q n z) atTop (𝓝 z))
    (hQadj : ∀ n, (Q n).adjoint = Q n)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (κ : ℝ) (z : ℝ → E) (hz : ContinuousOn z (Icc a b)) :
    TendstoUniformlyOn
      (fun n t => (A t - hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (z t))
      (fun _ => 0) atTop (Icc a b) := by
  simpa only [hilbertPaddedGalerkinOperator_adjoint_error _ _ _ (hQadj _)] using
    tendstoUniformlyOn_padded_projection_adjoint_error Q hM hQ A hA κ z hz

/-- Padded self-adjoint Galerkin compressions yield uniform convergence
    of adjoint detectors when their coercivity is retained. -/
theorem tendstoUniformlyOn_paddedGalerkin_adjoints
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (Q : ℕ → E →L[ℝ] E) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ z, Tendsto (fun n => Q n z) atTop (𝓝 z))
    (hQadj : ∀ n, (Q n).adjoint = Q n)
    (hQidem : ∀ n x, Q n (Q n x) = Q n x)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hAcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    (z : ℝ → E) (w : ℕ → ℝ → E) (φ : E)
    (hzterm : z b = φ) (hwterm : ∀ n, w n b = φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
      ((hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (w n t)) (Icc a b) t) :
    TendstoUniformlyOn w z atTop (Icc a b) := by
  have hB (n : ℕ) :
      ContinuousOn (fun t => hilbertPaddedGalerkinOperator (Q n) (A t) κ) (Icc a b) := by
    exact (continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)).add continuousOn_const
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have herror := tendstoUniformlyOn_paddedGalerkin_adjoint_error Q hM hQ hQadj A hA κ z hzc
  have hcoercive (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : E) :
      κ * ‖x‖ ^ 2 ≤ ⟪x, hilbertPaddedGalerkinOperator (Q n) (A t) κ x⟫_ℝ :=
    hilbertPaddedGalerkinOperator_coercive (Q n) (A t) κ (hQadj n) (hQidem n) (hAcoercive t ht) x
  exact tendstoUniformlyOn_hilbert_adjoints_of_uniform_trajectory_error hab hκ A
    (fun n t => hilbertPaddedGalerkinOperator (Q n) (A t) κ) hA hB hcoercive
    z w φ hzterm hwterm hz hw herror

end NavierStokes
