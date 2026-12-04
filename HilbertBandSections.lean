import HilbertDenseSections

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Extend a finite section of a closed band by the identity on the
    band's orthogonal complement. -/
noncomputable def hilbertBandSectionProjection (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (f : ℕ → E) (n : ℕ) : E →L[ℝ] E :=
  hilbertDenseSectionProjection f n + (ContinuousLinearMap.id ℝ E - W.starProjection)

theorem hilbertDenseSection_le {W : Submodule ℝ E} (f : ℕ → E)
    (hf : ∀ i, f i ∈ W) (n : ℕ) : hilbertDenseSection f n ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hf i

theorem hilbertBandSectionProjection_norm_le (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (f : ℕ → E) (n : ℕ) : ‖hilbertBandSectionProjection W f n‖ ≤ 3 := by
  have h₁ := hilbertDenseSectionProjection_norm_le f n
  have h₂ := W.starProjection_norm_le
  have h₃ : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h₄ := norm_sub_le (ContinuousLinearMap.id ℝ E) W.starProjection
  have h₅ := norm_add_le (hilbertDenseSectionProjection f n)
    (ContinuousLinearMap.id ℝ E - W.starProjection)
  change ‖hilbertDenseSectionProjection f n + (ContinuousLinearMap.id ℝ E - W.starProjection)‖ ≤ 3
  linarith only [h₁, h₂, h₃, h₄, h₅]

theorem hilbertBandSectionProjection_adjoint (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (f : ℕ → E) (n : ℕ) :
    (hilbertBandSectionProjection W f n).adjoint = hilbertBandSectionProjection W f n := by
  have hW : W.starProjection.adjoint = W.starProjection := W.starProjection_isSymmetric.clm_adjoint_eq
  simp only [hilbertBandSectionProjection, map_add, map_sub, ContinuousLinearMap.adjoint_id,
    hilbertDenseSectionProjection_adjoint, hW]

theorem hilbertBandSectionProjection_on_band {W : Submodule ℝ E} [W.HasOrthogonalProjection]
    (f : ℕ → E) (n : ℕ) {x : E} (hx : x ∈ W) :
    hilbertBandSectionProjection W f n x = hilbertDenseSectionProjection f n x := by
  have hW : W.starProjection x = x := (Submodule.starProjection_eq_self_iff).2 hx
  simp only [hilbertBandSectionProjection, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, hW, sub_self, add_zero]

/-- The restricted Galerkin section has finite dimension and remains
    inside the original band. -/
theorem hilbertBandSectionProjection_band_mem {W : Submodule ℝ E} [W.HasOrthogonalProjection]
    (f : ℕ → E) (hf : ∀ i, f i ∈ W) (n : ℕ) {x : E} (hx : x ∈ W) :
    hilbertBandSectionProjection W f n x ∈ hilbertDenseSection f n := by
  rw [hilbertBandSectionProjection_on_band f n hx]
  exact (hilbertDenseSection f n).starProjection_apply_mem x

theorem hilbertBandSectionProjection_idempotent {W : Submodule ℝ E} [W.HasOrthogonalProjection]
    (f : ℕ → E) (hf : ∀ i, f i ∈ W) (n : ℕ) (x : E) :
    hilbertBandSectionProjection W f n (hilbertBandSectionProjection W f n x) =
      hilbertBandSectionProjection W f n x := by
  let P := hilbertDenseSectionProjection f n
  let L := W.starProjection
  have hle : hilbertDenseSection f n ≤ W := hilbertDenseSection_le f hf n
  have hPL (v : E) : P (L v) = P v := by
    exact congrArg (fun T : E →L[ℝ] E => T v) (Submodule.starProjection_comp_starProjection_of_le hle)
  have hLP (v : E) : L (P v) = P v :=
    (Submodule.starProjection_eq_self_iff).2 (hle ((hilbertDenseSection f n).starProjection_apply_mem v))
  have hPP (v : E) : P (P v) = P v := hilbertDenseSectionProjection_idempotent f n v
  have hLL (v : E) : L (L v) = L v :=
    (Submodule.starProjection_eq_self_iff).2 (W.starProjection_apply_mem v)
  change P (P x + (x - L x)) + (P x + (x - L x) - L (P x + (x - L x))) =
    P x + (x - L x)
  simp only [map_add, map_sub, hPL, hLP, hPP, hLL]
  abel

/-- Dense generators in the band give ambient projections converging
    strongly to the identity, while each band restriction has finite rank. -/
theorem tendsto_hilbertBandSectionProjection {W : Submodule ℝ E} [W.HasOrthogonalProjection]
    (f : ℕ → E) (hf : ∀ i, f i ∈ W)
    (hdense : ∀ y ∈ W, ∀ ε > (0 : ℝ), ∃ i, ‖y - f i‖ < ε) (x : E) :
    Tendsto (fun n => hilbertBandSectionProjection W f n x) atTop (𝓝 x) := by
  have hy : W.starProjection x ∈ W := W.starProjection_apply_mem x
  have hlimit := tendsto_hilbertDenseSectionProjection f (W.starProjection x) (hdense _ hy)
  have hPL (n : ℕ) :
      hilbertDenseSectionProjection f n (W.starProjection x) = hilbertDenseSectionProjection f n x := by
    exact congrArg (fun T : E →L[ℝ] E => T x)
      (Submodule.starProjection_comp_starProjection_of_le (hilbertDenseSection_le f hf n))
  have hx : W.starProjection x + (x - W.starProjection x) = x := by abel
  simpa only [hPL, hx, hilbertBandSectionProjection, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply] using hlimit.add_const (x - W.starProjection x)

end NavierStokes
