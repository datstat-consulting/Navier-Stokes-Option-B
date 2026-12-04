import PeriodicAffineAdjointDerivativePairing
import PeriodicAffineCutoffAdjointTrajectory
import AffineEuclideanLerayOrthogonal
import HilbertProjectedAdjointLeakage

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

set_option maxHeartbeats 5000000 in
/-- The time derivative of the complex projected test pairs with the
    physical cutoff field as the forward generator acting on its Leray
    projection, paired with the original adjoint. -/
theorem periodicAffine_cutoff_forcedAdjointDerivative_pairing
    (U z g : Packet) (A : Packet →L[ℝ] Packet) (Vcut : V → Space) (Ψ' : V → C³)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut y))
    (hΨ' : ∀ᵐ y ∂vol, Ψ' y =
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (A.adjoint z - g)) y) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    (∫ y, dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut y)) =
      ⟪A (L U), z⟫_ℝ - ⟪L U, g⟫_ℝ := by
  intro L
  let v := L (A.adjoint z - g)
  have hphysical : (∫ y, dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut y)) =
      ⟪U, v⟫_ℝ := by
    change (∫ y, dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut y)) = (⟪U, v⟫_ℂ).re
    rw [L2.inner_def]
    calc
      _ = ∫ y, (⟪U y, v y⟫_ℂ).re := by
        apply integral_congr_ae
        filter_upwards [hU, hΨ'] with y hUy hΨy
        rw [hUy, ← hΨy, re_inner_complexAffineVelocity_left]
        rfl
      _ = _ := integral_re (𝕜 := ℂ) (L2.integrable_inner U v)
  rw [hphysical]
  calc
    _ = ⟪L U, A.adjoint z - g⟫_ℝ := by
      have h := ContinuousLinearMap.adjoint_inner_right L U (A.adjoint z - g)
      rw [affineEuclideanLeray_selfAdjoint] at h
      exact h
    _ = _ := by
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      rfl

/-- The derivative term in the cutoff weak equation is integrable on
    each chart slice under the same L² representations. -/
theorem periodicAffine_cutoff_forcedAdjointDerivative_integrable
    (U z g : Packet) (A : Packet →L[ℝ] Packet) (Vcut : V → Space) (Ψ' : V → C³)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut y))
    (hΨ' : ∀ᵐ y ∂vol, Ψ' y =
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (A.adjoint z - g)) y) :
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut y)) := by
  let v := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (A.adjoint z - g)
  have hi : Integrable (fun y : V => (⟪U y, v y⟫_ℂ).re) :=
    Complex.reCLM.integrable_comp (L2.integrable_inner U v)
  have hae : (fun y : V => (⟪U y, v y⟫_ℂ).re) =ᵐ[vol]
      fun y => dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut y) := by
    filter_upwards [hU, hΨ'] with y hUy hΨy
    rw [hUy, ← hΨy, re_inner_complexAffineVelocity_left]
    rfl
  exact hi.congr hae

end NavierStokes
