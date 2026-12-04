import AffinePacketTransportSkew

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem im_inner_complexAffineVelocity (r w : Space) :
    (⟪complexAffineVelocity r, complexAffineVelocity w⟫_ℂ).im = 0 := by
  rw [PiLp.inner_apply]
  change Complex.imCLM (∑ i, ⟪(r i : ℂ), (w i : ℂ)⟫_ℂ) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change (⟪(r i : ℂ), (w i : ℂ)⟫_ℂ).im = 0
  rw [RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- The complex pairing of two packets represented by real vector fields
    has zero imaginary part. -/
theorem im_inner_realRepresentedPackets_eq_zero (u v : Packet) (f g : V → Space)
    (hu : ∀ᵐ x ∂(volume : Measure V), u x = complexAffineVelocity (f x))
    (hv : ∀ᵐ x ∂(volume : Measure V), v x = complexAffineVelocity (g x)) :
    (⟪u, v⟫_ℂ).im = 0 := by
  calc
    _ = ∫ x : V, (⟪u x, v x⟫_ℂ).im := by
      rw [L2.inner_def]
      exact (Complex.imCLM.integral_comp_comm (L2.integrable_inner u v)).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hu, hv] with x hux hvx
      rw [hux, hvx]
      exact im_inner_complexAffineVelocity (f x) (g x)

/-- Real and imaginary packet components with skew transport combine to
    the real Hilbert-space skew pairing of the complex packet. -/
theorem complexPacket_transport_pairing_zero_of_components
    (u₁ u₂ t₁ t₂ : Packet)
    (h₁ : ⟪u₁, t₁⟫_ℝ = 0) (h₂ : ⟪u₂, t₂⟫_ℝ = 0)
    (h₁₂ : (⟪u₁, t₂⟫_ℂ).im = 0) (h₂₁ : (⟪u₂, t₁⟫_ℂ).im = 0) :
    ⟪u₁ + Complex.I • u₂, t₁ + Complex.I • t₂⟫_ℝ = 0 := by
  change (⟪u₁, t₁⟫_ℂ).re = 0 at h₁
  change (⟪u₂, t₂⟫_ℂ).re = 0 at h₂
  change (⟪u₁ + Complex.I • u₂, t₁ + Complex.I • t₂⟫_ℂ).re = 0
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_I, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  linarith only [h₁, h₂, h₁₂, h₂₁]

end NavierStokes
