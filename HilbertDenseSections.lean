import HilbertPaddedGalerkinTerminal

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The finite span of the first n vectors of a sequence. -/
noncomputable def hilbertDenseSection (f : ℕ → E) (n : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : Fin n => f i)

noncomputable instance hilbertDenseSection_finiteDimensional (f : ℕ → E) (n : ℕ) :
    FiniteDimensional ℝ (hilbertDenseSection f n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Orthogonal projection to a finite section. -/
noncomputable def hilbertDenseSectionProjection (f : ℕ → E) (n : ℕ) : E →L[ℝ] E :=
  (hilbertDenseSection f n).starProjection

theorem hilbertDenseSectionProjection_norm_le (f : ℕ → E) (n : ℕ) :
    ‖hilbertDenseSectionProjection f n‖ ≤ 1 :=
  (hilbertDenseSection f n).starProjection_norm_le

theorem hilbertDenseSectionProjection_adjoint (f : ℕ → E) (n : ℕ) :
    (hilbertDenseSectionProjection f n).adjoint = hilbertDenseSectionProjection f n :=
  (hilbertDenseSection f n).starProjection_isSymmetric.clm_adjoint_eq

theorem hilbertDenseSectionProjection_idempotent (f : ℕ → E) (n : ℕ) (x : E) :
    hilbertDenseSectionProjection f n (hilbertDenseSectionProjection f n x) =
      hilbertDenseSectionProjection f n x :=
  (Submodule.starProjection_eq_self_iff).2 ((hilbertDenseSection f n).starProjection_apply_mem x)

theorem mem_hilbertDenseSection (f : ℕ → E) {i n : ℕ} (hi : i < n) :
    f i ∈ hilbertDenseSection f n := by
  apply Submodule.subset_span
  exact ⟨⟨i, hi⟩, rfl⟩

/-- The error of the finite-section projection is at most twice the
    distance to any vector already registered in that section. -/
theorem norm_sub_hilbertDenseSectionProjection_le
    (f : ℕ → E) {i n : ℕ} (hi : i < n) (x : E) :
    ‖x - hilbertDenseSectionProjection f n x‖ ≤ 2 * ‖x - f i‖ := by
  let P := hilbertDenseSectionProjection f n
  have hfix : P (f i) = f i :=
    (Submodule.starProjection_eq_self_iff).2 (mem_hilbertDenseSection f hi)
  have heq : x - P x = (x - f i) - P (x - f i) := by
    rw [map_sub, hfix]
    abel
  rw [heq]
  calc
    _ ≤ ‖x - f i‖ + ‖P (x - f i)‖ := norm_sub_le _ _
    _ ≤ ‖x - f i‖ + ‖x - f i‖ :=
      add_le_add le_rfl ((hilbertDenseSection f n).norm_starProjection_apply_le _)
    _ = _ := by ring

/-- Finite-section projections converge strongly at every point
    approximable by the generating sequence. -/
theorem tendsto_hilbertDenseSectionProjection
    (f : ℕ → E) (x : E)
    (hdense : ∀ ε > (0 : ℝ), ∃ i, ‖x - f i‖ < ε) :
    Tendsto (fun n => hilbertDenseSectionProjection f n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i, hi⟩ := hdense (ε / 3) (by positivity)
  filter_upwards [eventually_ge_atTop (i + 1)] with n hn
  have hin : i < n := by omega
  have hbound := norm_sub_hilbertDenseSectionProjection_le f hin x
  rw [dist_eq_norm, norm_sub_rev]
  linarith only [hbound, hi, hε]

end NavierStokes
