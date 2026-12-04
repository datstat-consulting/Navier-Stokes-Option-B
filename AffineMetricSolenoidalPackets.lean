import AffineCoreCollar
import AffineDriftTimeResidual

/-!
# Metric and ordinary solenoidal packets

Raising the one-form index with the inverse metric converts the affine
Leray constraint into the ordinary divergence-free constraint. This does
not identify one fixed packet space in the original one-form coordinates.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

set_option maxRecDepth 4096

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

/-- The inverse metric on a one-form, acting pointwise on a packet. -/
noncomputable def affineRaisedPacket (D : C³ ≃L[ℂ] C³) : Packet →L[ℂ] Packet :=
  (D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap).compLpL 2 volume

/-- A metric-solenoidal Fourier polarization becomes ordinarily
    solenoidal after the inverse metric raises its index. -/
theorem affineRaisedLeraySymbol_is_euclidean_solenoidal
    (D : C³ ≃L[ℂ] C³) (ξ : V) (a : C³) :
    affineBesselLeraySymbol (ContinuousLinearEquiv.refl ℂ C³) ξ
      (D.toContinuousLinearMap.adjoint (D (affineBesselLeraySymbol D ξ a))) =
      D.toContinuousLinearMap.adjoint (D (affineBesselLeraySymbol D ξ a)) := by
  have h : ⟪affineFrequencyCovector ξ,
      D.toContinuousLinearMap.adjoint (D (affineBesselLeraySymbol D ξ a))⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact affineBesselLeraySymbol_solenoidal D ξ a
  rw [affineBesselLeraySymbol_apply]
  simp only [ContinuousLinearEquiv.refl_apply, h, zero_div, zero_smul, sub_zero]

/-- Raising an affine-Leray projected packet places it in the range of
    the ordinary Euclidean Leray projection. -/
theorem affineRaisedPacket_affinePhysicalLeray_is_euclidean_solenoidal
    (D : C³ ≃L[ℂ] C³) (u : Packet) :
    affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      (affineRaisedPacket D (affinePhysicalLeray D u)) =
      affineRaisedPacket D (affinePhysicalLeray D u) := by
  let R := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
  let v : Packet := 𝓕 u
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    (affineRaisedPacket D (affinePhysicalLeray D u))) : Packet) =
    𝓕 (affineRaisedPacket D (affinePhysicalLeray D u))
  rw [fourier_affinePhysicalLeray]
  have hF : (𝓕 (affineRaisedPacket D (affinePhysicalLeray D u)) : Packet) =
      R.compLpL 2 volume (affineBesselLerayCoordinate D v) := by
    dsimp only [affineRaisedPacket, R, v]
    rw [fourier_compLpL, fourier_affinePhysicalLeray]
  rw [hF]
  apply Lp.ext
  filter_upwards [coeFn_affineBesselLerayCoordinate (ContinuousLinearEquiv.refl ℂ C³)
      (R.compLpL 2 volume (affineBesselLerayCoordinate D v)),
    R.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) (affineBesselLerayCoordinate D v),
    coeFn_affineBesselLerayCoordinate D v] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  exact affineRaisedLeraySymbol_is_euclidean_solenoidal D ξ (v ξ)

/-- An annularly filtered transported snapshot becomes ordinarily
    solenoidal after raising the one-form index. -/
theorem affineRaised_annularTransportedSnapshot_is_euclidean_solenoidal
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (p : 𝓢(V, ℂ)) (u : Packet) :
    affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      (affineRaisedPacket D (affineAnnularVelocity p
        (transportedAffineProjectedShortTimeAntiWick A hdet D m ψ hψ u))) =
      affineRaisedPacket D (affineAnnularVelocity p
        (transportedAffineProjectedShortTimeAntiWick A hdet D m ψ hψ u)) := by
  let Q := vectorShortTimeAntiWick (affineAntiWickWindow A ψ)
    (affineAntiWickWindow_normalized A hdet ψ hψ) (affineExpandingAntiWickMask A m)
    (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
  change affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    (affineRaisedPacket D (affineAnnularVelocity p (affinePhysicalLeray D (Q (affinePhysicalLeray D u))))) =
    affineRaisedPacket D (affineAnnularVelocity p (affinePhysicalLeray D (Q (affinePhysicalLeray D u))))
  simp only [affineAnnularVelocity_affinePhysicalLeray]
  exact affineRaisedPacket_affinePhysicalLeray_is_euclidean_solenoidal D _

end NavierStokes
