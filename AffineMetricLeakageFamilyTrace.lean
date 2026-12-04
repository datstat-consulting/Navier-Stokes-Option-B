import AffineMetricCompleteLeakageBound

open MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The five signed terms of the affine metric-leakage time trace. -/
noncomputable def affineMetricLeakageFamilyTrace {ι : Type*}
    (P C : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (U s : ℝ → Packet) (w : ι → ℝ → Packet) (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) : ι → ℝ → ℝ :=
  fun i t =>
    ⟪S t (U t - G t (U t)), w i t⟫_ℝ + ⟪S t (G t (U t - P (U t))), w i t⟫_ℝ -
    ⟪U t - G t (U t), (T t).adjoint (w i t)⟫_ℝ -
    ⟪G t (U t - P (U t)), (T t).adjoint (w i t)⟫_ℝ -
    ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (s t - C (P (U t)))), w i t⟫_ℝ

end NavierStokes
