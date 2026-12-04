import AffineMetricLeakageFamilyTrace

open MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The bounded part of the metric-leakage detector, acting on the
    unprojected cutoff state. -/
noncomputable def affineMetricOrderZeroLeakageDetector {ι : Type*}
    (P : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (w : ι → ℝ → Packet) : ι → ℝ → Packet :=
  fun i t => (((S t - T t).comp
    (ContinuousLinearMap.id ℝ Packet - (G t).comp P)).adjoint (w i t))

set_option maxHeartbeats 6000000 in
/-- The physical five-term leakage trace is the bounded detector pairing
    plus the explicitly retained order-one coordinate commutator. -/
theorem affineMetricLeakageFamilyTrace_eq_orderZero_sub_commutator {ι : Type*}
    (P C : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (U s : ℝ → Packet) (w : ι → ℝ → Packet) (ρ : ℝ → Fin 3 → 𝓢(V, ℝ))
    (i : ι) (t : ℝ) :
    affineMetricLeakageFamilyTrace P C G S T U s w ρ i t =
      ⟪U t, affineMetricOrderZeroLeakageDetector P G S T w i t⟫_ℝ -
      ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (s t - C (P (U t)))), w i t⟫_ℝ := by
  have hpair : ⟪U t, affineMetricOrderZeroLeakageDetector P G S T w i t⟫_ℝ =
      ⟪(S t - T t) (U t - G t (P (U t))), w i t⟫_ℝ := by
    change ⟪U t, (((S t - T t).comp
      (ContinuousLinearMap.id ℝ Packet - (G t).comp P)).adjoint (w i t))⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hpair]
  change ⟪S t (U t - G t (U t)), w i t⟫_ℝ +
    ⟪S t (G t (U t - P (U t))), w i t⟫_ℝ -
    ⟪U t - G t (U t), (T t).adjoint (w i t)⟫_ℝ -
    ⟪G t (U t - P (U t)), (T t).adjoint (w i t)⟫_ℝ -
    ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (s t - C (P (U t)))), w i t⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.sub_apply, inner_sub_left]
  have hsum : (U t - G t (U t)) + G t (U t - P (U t)) = U t - G t (P (U t)) := by
    simp only [map_sub]
    abel
  have hS : ⟪S t (U t - G t (U t)), w i t⟫_ℝ +
      ⟪S t (G t (U t - P (U t))), w i t⟫_ℝ =
        ⟪S t (U t - G t (P (U t))), w i t⟫_ℝ := by
    rw [← inner_add_left, ← map_add, hsum]
  have hT : ⟪T t (U t - G t (U t)), w i t⟫_ℝ +
      ⟪T t (G t (U t - P (U t))), w i t⟫_ℝ =
        ⟪T t (U t - G t (P (U t))), w i t⟫_ℝ := by
    rw [← inner_add_left, ← map_add, hsum]
  have hcore : ⟪S t (U t - G t (U t)), w i t⟫_ℝ +
      ⟪S t (G t (U t - P (U t))), w i t⟫_ℝ -
      ⟪T t (U t - G t (U t)), w i t⟫_ℝ -
      ⟪T t (G t (U t - P (U t))), w i t⟫_ℝ =
      ⟪S t (U t - G t (P (U t))), w i t⟫_ℝ -
      ⟪T t (U t - G t (P (U t))), w i t⟫_ℝ := by
    rw [← hS, ← hT]
    ring
  exact congrArg (fun r : ℝ => r -
    ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (s t - C (P (U t)))), w i t⟫_ℝ) hcore

private theorem continuousOn_orderZeroAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : Set ℝ}
    (B : ℝ → H →L[ℝ] H) (hB : ContinuousOn B J) :
    ContinuousOn (fun t => (B t).adjoint) J :=
  ContinuousLinearMap.adjoint.continuous.comp_continuousOn hB

set_option synthInstance.maxHeartbeats 1000000 in
/-- On a regular chart, continuous coefficients and tests give a
    continuous order-zero detector. -/
theorem continuousOn_affineMetricOrderZeroLeakageDetector {ι : Type*} {J : Set ℝ}
    (P : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (w : ι → ℝ → Packet) (hG : ContinuousOn G J) (hS : ContinuousOn S J)
    (hT : ContinuousOn T J) (hw : ∀ i, ContinuousOn (w i) J) :
    ∀ i, ContinuousOn (affineMetricOrderZeroLeakageDetector P G S T w i) J := by
  intro i
  have hOp : ContinuousOn (fun t => (S t - T t).comp
      (ContinuousLinearMap.id ℝ Packet - (G t).comp P)) J :=
    (hS.sub hT).clm_comp (continuousOn_const.sub (hG.clm_comp continuousOn_const))
  have hadj : ContinuousOn (fun t => ((S t - T t).comp
      (ContinuousLinearMap.id ℝ Packet - (G t).comp P)).adjoint) J :=
    continuousOn_orderZeroAdjoint _ hOp
  simpa only [affineMetricOrderZeroLeakageDetector] using hadj.clm_apply (hw i)

end NavierStokes
