import AffineLerayAdjointRange

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem adjoint_eq_self_of_adjoint_comp_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (L : H →L[ℝ] H)
    (hL : L.adjoint.comp L = L) : L.adjoint = L := by
  have h := congrArg (fun T : H →L[ℝ] H => T.adjoint) hL
  change (L.adjoint.comp L).adjoint = L.adjoint at h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at h
  exact h.symm.trans hL

/-- The ordinary Leray operator is an orthogonal projection on the real
    packet Hilbert space. -/
theorem affineEuclideanLeray_selfAdjoint :
    (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)).adjoint =
      affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) := by
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  have hproduct : L.adjoint.comp L = L := by
    apply ContinuousLinearMap.ext
    intro v
    change L.adjoint (L v) = L v
    apply affinePhysicalLeray_adjoint_eq_self_of_euclidean
    exact affinePhysicalLeray_idempotent (ContinuousLinearEquiv.refl ℂ C³) v
  exact adjoint_eq_self_of_adjoint_comp_self L hproduct

theorem norm_affineEuclideanLeray_le_one :
    ‖affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)‖ ≤ 1 := by
  have h := norm_affinePhysicalLeray_le (ContinuousLinearEquiv.refl ℂ C³)
  change ‖affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)‖ ≤
    ‖ContinuousLinearMap.id ℂ C³‖ * ‖ContinuousLinearMap.id ℂ C³‖ at h
  have hid : ‖ContinuousLinearMap.id ℂ C³‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact h.trans (by nlinarith [norm_nonneg (ContinuousLinearMap.id ℂ C³)])

end NavierStokes
