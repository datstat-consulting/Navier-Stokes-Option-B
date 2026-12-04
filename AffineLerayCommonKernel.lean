import AffineLerayAdjointRange

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- Affine Leray symbols have the same pressure-gradient kernel. -/
theorem affineBesselLeraySymbol_comp_commonKernel
    (D E : C³ ≃L[ℂ] C³) (ξ : V) (a : C³) :
    affineBesselLeraySymbol D ξ (affineBesselLeraySymbol E ξ a) =
      affineBesselLeraySymbol D ξ a := by
  rw [affineBesselLeraySymbol_apply E ξ a, map_sub, map_smul,
    affineBesselLeraySymbol_kills_pressure, smul_zero, sub_zero]

set_option maxHeartbeats 6000000 in
/-- Applying a second affine Leray projection only changes the pressure
    component and therefore has no effect on the first projection. -/
theorem affineBesselLerayCoordinate_comp_commonKernel
    (D E : C³ ≃L[ℂ] C³) (u : Packet) :
    affineBesselLerayCoordinate D (affineBesselLerayCoordinate E u) =
      affineBesselLerayCoordinate D u := by
  apply Lp.ext
  filter_upwards [coeFn_affineBesselLerayCoordinate D (affineBesselLerayCoordinate E u),
    coeFn_affineBesselLerayCoordinate E u, coeFn_affineBesselLerayCoordinate D u] with ξ hDE hE hD
  rw [hDE, hE, hD, affineBesselLeraySymbol_comp_commonKernel]

/-- All physical affine Leray projections share the pressure-gradient
    kernel, including the Euclidean projection. -/
theorem affinePhysicalLeray_comp_commonKernel
    (D E : C³ ≃L[ℂ] C³) (u : Packet) :
    affinePhysicalLeray D (affinePhysicalLeray E u) = affinePhysicalLeray D u := by
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affinePhysicalLeray D (affinePhysicalLeray E u)) : Packet) =
    𝓕 (affinePhysicalLeray D u)
  rw [fourier_affinePhysicalLeray, fourier_affinePhysicalLeray, fourier_affinePhysicalLeray,
    affineBesselLerayCoordinate_comp_commonKernel]

end NavierStokes
