import AffineMetricSolenoidalPackets

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

/-- Lower a raised packet using the metric inverse to the raising map. -/
noncomputable def affineLoweredPacket (D : C³ ≃L[ℂ] C³) : Packet →L[ℂ] Packet :=
  (D.symm.toContinuousLinearMap.comp D.symm.toContinuousLinearMap.adjoint).compLpL 2 volume

/-- Raising and then lowering a packet returns the original one-form. -/
theorem affineLoweredPacket_affineRaisedPacket (D : C³ ≃L[ℂ] C³) (u : Packet) :
    affineLoweredPacket D (affineRaisedPacket D u) = u := by
  let R := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
  let L := D.symm.toContinuousLinearMap.comp D.symm.toContinuousLinearMap.adjoint
  have hcomp : D.symm.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℂ C³ := by
    have h : D.toContinuousLinearMap.comp D.symm.toContinuousLinearMap = ContinuousLinearMap.id ℂ C³ := by
      apply ContinuousLinearMap.ext
      exact D.apply_symm_apply
    rw [← ContinuousLinearMap.adjoint_comp, h, ContinuousLinearMap.adjoint_id]
  have hpoint (v : C³) : L (R v) = v := by
    have h := congrArg (fun f : C³ →L[ℂ] C³ => f (D v)) hcomp
    change D.symm.toContinuousLinearMap.adjoint (D.toContinuousLinearMap.adjoint (D v)) = D v at h
    change D.symm (D.symm.toContinuousLinearMap.adjoint (D.toContinuousLinearMap.adjoint (D v))) = v
    rw [h, D.symm_apply_apply]
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) (affineRaisedPacket D u),
    R.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) u] with x h₁ h₂
  change (L.compLpL 2 volume (R.compLpL 2 volume u)) x = L ((R.compLpL 2 volume u) x) at h₁
  change (L.compLpL 2 volume (R.compLpL 2 volume u)) x = u x
  rw [h₁, h₂, hpoint]

/-- The lowering map has the square of the inverse-frame norm as a bound. -/
theorem norm_affineLoweredPacket_le (D : C³ ≃L[ℂ] C³) :
    ‖affineLoweredPacket D‖ ≤ ‖D.symm.toContinuousLinearMap‖ ^ 2 := by
  calc
    _ ≤ ‖D.symm.toContinuousLinearMap.comp D.symm.toContinuousLinearMap.adjoint‖ :=
      ContinuousLinearMap.norm_compLpL_le _
    _ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖D.symm.toContinuousLinearMap.adjoint‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map, pow_two]

/-- An approximation in raised coordinates transfers back with the
    explicit inverse-frame loss. -/
theorem norm_affineLoweredPacket_approximation_le
    (D : C³ ≃L[ℂ] C³) (u v : Packet) {E : ℝ}
    (hD : ‖D.symm.toContinuousLinearMap‖ ≤ E) :
    ‖u - affineLoweredPacket D v‖ ≤ E ^ 2 * ‖affineRaisedPacket D u - v‖ := by
  have hL : ‖affineLoweredPacket D‖ ≤ E ^ 2 :=
    (norm_affineLoweredPacket_le D).trans (pow_le_pow_left₀ (norm_nonneg _) hD 2)
  calc
    ‖u - affineLoweredPacket D v‖ = ‖affineLoweredPacket D (affineRaisedPacket D u - v)‖ := by
      rw [map_sub, affineLoweredPacket_affineRaisedPacket]
    _ ≤ ‖affineLoweredPacket D‖ * ‖affineRaisedPacket D u - v‖ :=
      (affineLoweredPacket D).le_opNorm _
    _ ≤ E ^ 2 * ‖affineRaisedPacket D u - v‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)

end NavierStokes
