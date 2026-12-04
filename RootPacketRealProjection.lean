import AffineCutoffGradientProduct
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev realVelocityValue : C³ →L[ℝ] C³ :=
  complexAffineVelocityCLM.comp complexPacketRealVelocity

/-- The physical real part of a root velocity packet, embedded back
    into the complex packet space. -/
noncomputable def rootPacketRealProjection : Packet →L[ℝ] Packet :=
  realVelocityValue.compLpL 2 vol

theorem coeFn_rootPacketRealProjection (u : Packet) :
    (rootPacketRealProjection u : V → C³) =ᵐ[vol]
      fun x => complexAffineVelocity (complexPacketRealVelocity (u x)) :=
  realVelocityValue.coeFn_compLpL u

theorem rootPacketRealProjection_eq_self_of_real_input
    (input : Packet) (u : V → Space)
    (hInput : ∀ᵐ x ∂vol, input x = complexAffineVelocity (u x)) :
    rootPacketRealProjection input = input := by
  apply Lp.ext
  filter_upwards [hInput, coeFn_rootPacketRealProjection input] with x hi hp
  have hReal : complexPacketRealVelocity (complexAffineVelocity (u x)) = u x :=
    funext fun j => Complex.ofReal_re (u x j)
  calc
    _ = complexAffineVelocity (complexPacketRealVelocity (input x)) := hp
    _ = complexAffineVelocity (u x) := by rw [hi, hReal]
    _ = _ := hi.symm

theorem norm_rootPacketRealProjection_le_one : ‖rootPacketRealProjection‖ ≤ 1 := by
  refine realVelocityValue.norm_compLpL_le.trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_)
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change ‖((z i).re : ℂ)‖ ^ 2 ≤ ‖z i‖ ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

set_option maxHeartbeats 750000 in
/-- A detector with real input sees exactly the same real pairing
    against the complex masked snapshot and its physical real part. -/
theorem re_inner_rootPacketRealProjection_of_real_input
    (input masked : Packet) (u : V → Space)
    (hInput : ∀ᵐ x ∂vol, input x = complexAffineVelocity (u x)) :
    (⟪input, rootPacketRealProjection masked⟫_ℂ).re = (⟪input, masked⟫_ℂ).re := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, (⟪input x, rootPacketRealProjection masked x⟫_ℂ).re :=
      (integral_re (𝕜 := ℂ) (L2.integrable_inner input (rootPacketRealProjection masked))).symm
    _ = ∫ x, (⟪input x, masked x⟫_ℂ).re := by
      apply integral_congr_ae
      filter_upwards [hInput, coeFn_rootPacketRealProjection masked] with x hi hp
      rw [hi, hp, re_inner_complexAffineVelocity, re_inner_complexAffineVelocity_left]
      rfl
    _ = _ := integral_re (𝕜 := ℂ) (L2.integrable_inner input masked)

theorem le_norm_realPacketProjection_of_detector
    (input masked : Packet) (u : V → Space)
    (hInput : ∀ᵐ x ∂vol, input x = complexAffineVelocity (u x)) {δ : ℝ}
    (hHit : δ ≤ (⟪input, masked⟫_ℂ).re) :
    δ ≤ ‖input‖ * ‖rootPacketRealProjection masked‖ := by
  rw [← re_inner_rootPacketRealProjection_of_real_input input masked u hInput] at hHit
  exact hHit.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)))

end NavierStokes
