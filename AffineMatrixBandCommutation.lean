import AffineMatrixBandGalerkin

open MeasureTheory Set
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

/-- The orthogonal projection onto a measurable Fourier band commutes
    with every spatially constant matrix. -/
theorem packetFourierBand_projection_commutes {K : Set V} (hK : MeasurableSet K)
    (M : MatrixMap) (u : Packet) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    (packetFourierBand K).starProjection (M.compLpL 2 volume u) =
      M.compLpL 2 volume ((packetFourierBand K).starProjection u) := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  let W := packetFourierBand K
  let B := (M.compLpL 2 (volume : Measure V)).restrictScalars ℝ
  have hB (x : Packet) (hx : x ∈ W) : B x ∈ W := packetFourierBand_compLpL K M hx
  have hBadj (x : Packet) (hx : x ∈ W) : B.adjoint x ∈ W := by
    rw [show B.adjoint = (M.adjoint.compLpL 2 (volume : Measure V)).restrictScalars ℝ from
      affinePointwiseOperator_adjoint M]
    exact packetFourierBand_compLpL K M.adjoint hx
  exact starProjection_commutes_of_invariant W B hB hBadj u

set_option maxHeartbeats 4000000 in
/-- Both the finite section and the complement padding commute with
    constant affine metric matrices. -/
theorem affineMatrixBandProjection_commutes {K : Set V} (hK : MeasurableSet K)
    (f : ℕ → Packet) (n : ℕ) (M : MatrixMap) (u : Packet) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    affineMatrixBandProjection (packetFourierBand K) f n (M.compLpL 2 volume u) =
      M.compLpL 2 volume (affineMatrixBandProjection (packetFourierBand K) f n u) := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  let P := (affineMatrixSection f n).starProjection
  let L := (packetFourierBand K).starProjection
  let B := M.compLpL 2 (volume : Measure V)
  have hP : P (B u) = B (P u) := affineMatrixSection_projection_commutes f n M u
  have hL : L (B u) = B (L u) := packetFourierBand_projection_commutes hK M u
  change P (B u) + (B u - L (B u)) = B (P u + (u - L u))
  rw [map_add, map_sub, hP, hL]

end NavierStokes
