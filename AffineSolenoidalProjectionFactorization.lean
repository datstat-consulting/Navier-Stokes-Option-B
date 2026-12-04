import AffineSolenoidalGalerkinSections
import AffineBandDiffusionCancellation
import AffineEuclideanLerayOrthogonal

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Orthogonal projection onto the solenoidal Fourier band equals the
    commuting Fourier-band and Euclidean Leray projections. -/
theorem annularSolenoidalProjection_eq_bandLeray
    {K : Set V} (hK : IsCompact K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ∀ x : Packet, Q x = P (L x) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let W := annularEuclideanSolenoidalBand K
  letI : CompleteSpace W := (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro P Q L x
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hQadj : Q.adjoint = Q := W.starProjection_isSymmetric.clm_adjoint_eq
  have hLadj : L.adjoint = L := affineEuclideanLeray_selfAdjoint
  have hsymP (u v : Packet) : ⟪u, P v⟫_ℝ = ⟪P u, v⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right P u v
    rw [hPadj] at h
    exact h
  have hsymQ (u v : Packet) : ⟪u, Q v⟫_ℝ = ⟪Q u, v⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right Q u v
    rw [hQadj] at h
    exact h
  have hsymL (u v : Packet) : ⟪u, L v⟫_ℝ = ⟪L u, v⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right L u v
    rw [hLadj] at h
    exact h
  have hcomm (u : Packet) : P (L u) = L (P u) :=
    affineEuclideanLeray_commutes_bandProjection hK.isClosed.measurableSet u
  have hyW : P (L x) ∈ W := by
    apply mem_annularEuclideanSolenoidalBand.mpr
    refine ⟨(packetFourierBand K).starProjection_apply_mem _, ?_⟩
    rw [← hcomm, affinePhysicalLeray_idempotent]
  have hQy : Q (P (L x)) = P (L x) := (Submodule.starProjection_eq_self_iff).2 hyW
  have heq : Q (P (L x)) = Q x := by
    apply ext_inner_left ℝ
    intro v
    have hvW : Q v ∈ W := W.starProjection_apply_mem v
    have hvP : P (Q v) = Q v := (Submodule.starProjection_eq_self_iff).2
      (mem_annularEuclideanSolenoidalBand.mp hvW).1
    have hvL : L (Q v) = Q v := (mem_annularEuclideanSolenoidalBand.mp hvW).2
    calc
      ⟪v, Q (P (L x))⟫_ℝ = ⟪Q v, P (L x)⟫_ℝ := hsymQ _ _
      _ = ⟪P (Q v), L x⟫_ℝ := hsymP _ _
      _ = ⟪Q v, L x⟫_ℝ := by rw [hvP]
      _ = ⟪L (Q v), x⟫_ℝ := hsymL _ _
      _ = ⟪Q v, x⟫_ℝ := by rw [hvL]
      _ = ⟪v, Q x⟫_ℝ := (hsymQ _ _).symm
  exact heq.symm.trans hQy

end NavierStokes
