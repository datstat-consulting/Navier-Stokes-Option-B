import AffineCoreQuadraticResidual
import AffineBesselDirection
import AffineMovingBesselAntiWick

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- The real-linear order-minus-three coordinate used for affine momentum. -/
noncomputable abbrev affineMomentumSnapshot : Packet →L[ℝ] Packet :=
  @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num)

local notation "J₃" => affineMomentumSnapshot

/-- Apply the pressure cancellation in the continuous linear Sobolev coordinate. -/
theorem affinePressureSnapshotCLM_eq_zero (D : C³ ≃L[ℂ] C³) (pressure : Packet)
    (h : affineBesselLerayCoordinate D (negativeBesselSnapshot 3 (by norm_num) pressure) = 0) :
    affineBesselLerayCoordinate D (J₃ pressure) = 0 := by
  unfold affineMomentumSnapshot
  rw [@negativeBesselSnapshotCLM_apply C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)]
  exact h

/-- Applying the two-sided mask removes the pressure gradient and the
    longitudinal part of the physical stress. -/
theorem affineMaskedMomentum_eq_of_projectedStress
    (D : C³ ≃L[ℂ] C³) (metric : C³ →L[ℂ] C³)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L : V ≃L[ℝ] V) (hdet : LinearMap.det L.toLinearEquiv.toLinearMap = 1) (m : ℕ)
    (U du pressure stress : Packet)
    (hConv : affineBesselConvectionL1 D metric U U = affineBesselLerayCoordinate D (J₃ stress))
    (hPressure : affineBesselLerayCoordinate D (J₃ pressure) = 0) :
    let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) L hdet D m
    Q (J₃ du + affineBesselConvectionL1 D metric U U) = Q (J₃ (du - pressure + stress)) := by
  intro Q
  have hProject :
      affineBesselLerayCoordinate D (J₃ du + affineBesselLerayCoordinate D (J₃ stress)) =
        affineBesselLerayCoordinate D (J₃ (du - pressure + stress)) := by
    simp only [map_add, affineBesselLerayCoordinate_idempotent, map_sub, hPressure, sub_zero]
  simp only [Q, movingProjectedNegativeBesselAntiWick, ContinuousLinearMap.comp_apply, hConv, hProject]

/-- For a moving input frequency cutoff, subtract its explicit rate from
    the input derivative in the core identity. The rate then occurs in
    the difference between the masked derivative and the derivative of
    the masked state. -/
theorem affineMaskedMomentum_eq_of_cutoffSourceBalance
    (D : C³ ≃L[ℂ] C³) (metric : C³ →L[ℂ] C³)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L : V ≃L[ℝ] V) (hdet : LinearMap.det L.toLinearEquiv.toLinearMap = 1) (m : ℕ)
    (U du pressure stress low high shell rate : Packet)
    (hConv : affineBesselConvectionL1 D metric U U = affineBesselLerayCoordinate D (J₃ stress))
    (hPressure : affineBesselLerayCoordinate D (J₃ pressure) = 0)
    (hBalance : du - pressure + stress = low + high + shell + rate) :
    let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) L hdet D m
    Q (J₃ (du - rate) + affineBesselConvectionL1 D metric U U) =
      Q (J₃ low + J₃ high + J₃ shell + J₃ pressure) := by
  intro Q
  have hP : Q (J₃ pressure) = 0 := by
    simp only [Q, movingProjectedNegativeBesselAntiWick, ContinuousLinearMap.comp_apply,
      hPressure, map_zero]
  have h := affineMaskedMomentum_eq_of_projectedStress D metric ψ hψ L hdet m
    U du pressure stress hConv hPressure
  change Q (J₃ du + affineBesselConvectionL1 D metric U U) = Q (J₃ (du - pressure + stress)) at h
  rw [hBalance] at h
  calc
    _ = Q (J₃ du + affineBesselConvectionL1 D metric U U) - Q (J₃ rate) := by
      simp only [map_add, map_sub]
      abel
    _ = _ := by
      rw [h]
      simp only [map_add, hP, add_zero]
      abel

#print axioms affinePressureSnapshotCLM_eq_zero
#print axioms affineMaskedMomentum_eq_of_projectedStress
#print axioms affineMaskedMomentum_eq_of_cutoffSourceBalance

end NavierStokes
