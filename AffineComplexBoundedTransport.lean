import AffineComplexTransportSkew

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- Bounded divergence-free transport has zero real energy work for a
    complex packet whose real and imaginary components have L² gradients. -/
theorem complexPacket_transport_pairing_zero_of_bounded_drift
    {W₁ W₂ v : Space → Space} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hW₁ : ContDiff ℝ 1 W₁) (hW₂ : ContDiff ℝ 1 W₂) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ x, spatialDivergence v x = 0)
    (hbound : ∀ x (i : Fin 3), |v x i| ≤ B)
    (hDbound : ∀ x (i : Fin 3), |coordinateDerivative i (fun y => v y i) x| ≤ C)
    (hW₁₂ : MemLp W₁ 2 volume) (hW₂₂ : MemLp W₂ 2 volume)
    (hDW₁₂ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ W₁ x (basis i)) 2 volume)
    (hDW₂₂ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ W₂ x (basis i)) 2 volume)
    (u₁ u₂ t₁ t₂ : Packet)
    (hu₁ : ∀ᵐ x ∂(volume : Measure V), u₁ x =
      complexAffineVelocity (W₁ ((EuclideanSpace.equiv (Fin 3) ℝ) x)))
    (hu₂ : ∀ᵐ x ∂(volume : Measure V), u₂ x =
      complexAffineVelocity (W₂ ((EuclideanSpace.equiv (Fin 3) ℝ) x)))
    (ht₁ : ∀ᵐ x ∂(volume : Measure V), t₁ x =
      complexAffineVelocity (fderiv ℝ W₁ ((EuclideanSpace.equiv (Fin 3) ℝ) x)
        (v ((EuclideanSpace.equiv (Fin 3) ℝ) x))))
    (ht₂ : ∀ᵐ x ∂(volume : Measure V), t₂ x =
      complexAffineVelocity (fderiv ℝ W₂ ((EuclideanSpace.equiv (Fin 3) ℝ) x)
        (v ((EuclideanSpace.equiv (Fin 3) ℝ) x)))) :
    ⟪u₁ + Complex.I • u₂, t₁ + Complex.I • t₂⟫_ℝ = 0 := by
  apply complexPacket_transport_pairing_zero_of_components u₁ u₂ t₁ t₂
  · exact affine_realPacket_transport_pairing_zero hB hC hW₁ hv hdiv hbound hDbound hW₁₂ hDW₁₂ u₁ t₁ hu₁ ht₁
  · exact affine_realPacket_transport_pairing_zero hB hC hW₂ hv hdiv hbound hDbound hW₂₂ hDW₂₂ u₂ t₂ hu₂ ht₂
  · exact im_inner_realRepresentedPackets_eq_zero u₁ t₂ _ _ hu₁ ht₂
  · exact im_inner_realRepresentedPackets_eq_zero u₂ t₁ _ _ hu₂ ht₁

end NavierStokes
