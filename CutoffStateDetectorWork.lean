import CutoffStateCoordinateUniqueness

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- A detector has the same signed work against any two L² representatives
    of the same cutoff state on the integration interval. -/
theorem cutoffState_detectorWork_eq
    {a b : ℝ} (U Uref g : ℝ → Packet) (field : ℝ → V → C³)
    (hU : ∀ t ∈ uIcc a b, (U t : V → C³) =ᵐ[vol] field t)
    (hUref : ∀ t ∈ uIcc a b, (Uref t : V → C³) =ᵐ[vol] field t) :
    (∫ t in a..b, ⟪U t, g t⟫_ℝ) = ∫ t in a..b, ⟪Uref t, g t⟫_ℝ := by
  apply intervalIntegral.integral_congr
  intro t ht
  have h : U t = Uref t := Lp.ext ((hU t ht).trans (hUref t ht).symm)
  change ⟪U t, g t⟫_ℝ = ⟪Uref t, g t⟫_ℝ
  rw [h]

end NavierStokes
