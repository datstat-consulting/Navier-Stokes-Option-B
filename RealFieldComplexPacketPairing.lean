import PeriodicAffineAdjointDerivativePairing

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

/-- A real physical field and a complex packet representative pair through
    the real Hilbert inner product of their `L²` packets. -/
theorem realField_complexPacket_pairing
    (U v : Packet) (field : V → Space) (Ψ : V → C³)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (field y))
    (hΨ : ∀ᵐ y ∂vol, v y = Ψ y) :
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (field y)) ∧
      (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (field y)) = ⟪U, v⟫_ℝ := by
  have hi : Integrable (fun y : V => (⟪U y, v y⟫_ℂ).re) :=
    Complex.reCLM.integrable_comp (L2.integrable_inner U v)
  have hae : (fun y : V => (⟪U y, v y⟫_ℂ).re) =ᵐ[vol]
      fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (field y) := by
    filter_upwards [hU, hΨ] with y hUy hΨy
    rw [hUy, hΨy, re_inner_complexAffineVelocity_left]
    rfl
  refine ⟨hi.congr hae, ?_⟩
  change (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (field y)) = (⟪U, v⟫_ℂ).re
  rw [L2.inner_def]
  calc
    _ = ∫ y, (⟪U y, v y⟫_ℂ).re := integral_congr_ae hae.symm
    _ = _ := integral_re (𝕜 := ℂ) (L2.integrable_inner U v)

end NavierStokes
