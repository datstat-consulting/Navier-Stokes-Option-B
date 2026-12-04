import RealFieldComplexPacketPairing

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)

/-- A real source work is independent of the chosen almost-everywhere
    representative of its complex packet test. -/
theorem affineRealWork_eq_of_ae_test_representatives
    (field : V → Space) (Ψ Φ : V → C³) (hrep : Ψ =ᵐ[vol] Φ) :
    (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (field y)) =
      ∫ y : V, dotVelocity (complexPacketRealVelocity (Φ y)) (field y) := by
  apply integral_congr_ae
  filter_upwards [hrep] with y hy
  rw [hy]

/-- The corresponding time-integrated works agree on every interval when
    the packet representatives agree on each time slice. -/
theorem affineRealWork_interval_eq_of_ae_test_representatives
    {a b : ℝ} (hab : a ≤ b) (field : ℝ → V → Space) (Ψ Φ : ℝ → V → C³)
    (hrep : ∀ t ∈ Icc a b, Ψ t =ᵐ[vol] Φ t) :
    (∫ t in a..b, ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ t y)) (field t y)) =
      ∫ t in a..b, ∫ y : V, dotVelocity (complexPacketRealVelocity (Φ t y)) (field t y) := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact affineRealWork_eq_of_ae_test_representatives (field t) (Ψ t) (Φ t) (hrep t ht)

end NavierStokes
