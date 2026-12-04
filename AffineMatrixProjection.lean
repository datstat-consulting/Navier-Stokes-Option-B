import AffineMatrixInvariantSections
import HilbertInvariantProjection

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The adjoint of a constant matrix acting on packets is the pointwise
    action of the matrix adjoint. -/
theorem affinePointwiseOperator_adjoint (M : MatrixMap) :
    ((M.compLpL 2 (volume : Measure V)).restrictScalars ℝ).adjoint =
      (M.adjoint.compLpL 2 (volume : Measure V)).restrictScalars ℝ := by
  have hpair (u v : Packet) :
      ⟪M.compLpL 2 (volume : Measure V) u, v⟫_ℂ =
        ⟪u, M.adjoint.compLpL 2 (volume : Measure V) v⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [M.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) u,
      M.adjoint.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) v] with x hM hMadj
    rw [hM, hMadj]
    exact (ContinuousLinearMap.adjoint_inner_right M (u x) (v x)).symm
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  change (⟪M.compLpL 2 (volume : Measure V) u, v⟫_ℂ).re =
    (⟪u, M.adjoint.compLpL 2 (volume : Measure V) v⟫_ℂ).re
  exact congrArg Complex.re (hpair u v)

/-- The orthogonal projection onto a matrix-invariant finite annular
    section commutes with every constant frame coefficient. -/
theorem affineMatrixSection_projection_commutes (f : ℕ → Packet) (n : ℕ)
    (M : MatrixMap) (u : Packet) :
    (affineMatrixSection f n).starProjection (M.compLpL 2 volume u) =
      M.compLpL 2 volume ((affineMatrixSection f n).starProjection u) := by
  let W := affineMatrixSection f n
  let B := (M.compLpL 2 (volume : Measure V)).restrictScalars ℝ
  have hB (x : Packet) (hx : x ∈ W) : B x ∈ W :=
    affineMatrixSection_invariant f n M hx
  have hBadj (x : Packet) (hx : x ∈ W) : B.adjoint x ∈ W := by
    rw [show B.adjoint = (M.adjoint.compLpL 2 (volume : Measure V)).restrictScalars ℝ from
      affinePointwiseOperator_adjoint M]
    exact affineMatrixSection_invariant f n M.adjoint hx
  exact starProjection_commutes_of_invariant W B hB hBadj u

end NavierStokes
