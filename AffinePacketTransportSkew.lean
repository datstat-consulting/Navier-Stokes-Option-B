import AffineTransportSkewBounded
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 2000000 in
/-- The physical divergence-free transport cancellation is the real
    Hilbert pairing cancellation for the corresponding packet fields. -/
theorem affine_realPacket_transport_pairing_zero {W v : Space → Space}
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hW : ContDiff ℝ 1 W) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ x, spatialDivergence v x = 0)
    (hbound : ∀ x (i : Fin 3), |v x i| ≤ B)
    (hDbound : ∀ x (i : Fin 3), |coordinateDerivative i (fun y => v y i) x| ≤ C)
    (hW₂ : MemLp W 2 volume)
    (hDW₂ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ W x (basis i)) 2 volume)
    (u t : Packet)
    (hu : ∀ᵐ x ∂(volume : Measure V), u x =
      complexAffineVelocity (W ((EuclideanSpace.equiv (Fin 3) ℝ) x)))
    (ht : ∀ᵐ x ∂(volume : Measure V), t x =
      complexAffineVelocity (fderiv ℝ W ((EuclideanSpace.equiv (Fin 3) ℝ) x)
        (v ((EuclideanSpace.equiv (Fin 3) ℝ) x)))) :
    ⟪u, t⟫_ℝ = 0 := by
  let chart := EuclideanSpace.equiv (Fin 3) ℝ
  have hchart : MeasurePreserving (chart : V → Space) volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  let work (y : Space) := dotVelocity (W y) (fderiv ℝ W y (v y))
  have hzero : (∫ y, work y) = 0 :=
    integral_dotVelocity_self_transport_eq_zero_of_bounded_drift hB hC hW hv hdiv hbound hDbound hW₂ hDW₂
  change (⟪u, t⟫_ℂ).re = 0
  calc
    _ = ∫ x : V, (⟪u x, t x⟫_ℂ).re := by
      rw [L2.inner_def]
      exact (integral_re (𝕜 := ℂ) (L2.integrable_inner u t)).symm
    _ = ∫ y, work y := by
      rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding work]
      apply integral_congr_ae
      filter_upwards [hu, ht] with x hux htx
      rw [hux, htx, re_inner_complexAffineVelocity]
      simp only [work, chart, dotVelocity, mul_comm]
    _ = 0 := hzero

end NavierStokes
