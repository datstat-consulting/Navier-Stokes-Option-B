import RootPacketRealProjectionBand
import AffineLerayAdjointRange

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private noncomputable def conjValue (v : C³) : C³ := WithLp.toLp 2 (fun j => star (v j))

private theorem complexVelocity_value_decomposition (v : C³) :
    v = complexAffineVelocity (complexPacketRealVelocity v) +
      Complex.I • complexAffineVelocity (fun j => (v j).im) := by
  apply PiLp.ext
  intro j
  change v j = ((v j).re : ℂ) + Complex.I * ((v j).im : ℂ)
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

private theorem conjValue_decomposition (v : C³) :
    conjValue v = complexAffineVelocity (complexPacketRealVelocity v) -
      Complex.I • complexAffineVelocity (fun j => (v j).im) := by
  apply PiLp.ext
  intro j
  change star (v j) = ((v j).re : ℂ) - Complex.I * ((v j).im : ℂ)
  apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

private theorem realPart_complexVelocity_decomposition (u v : Space) :
    complexPacketRealVelocity (complexAffineVelocity u + Complex.I • complexAffineVelocity v) = u := by
  funext j
  change (((u j : ℂ) + Complex.I * (v j : ℂ)).re) = u j
  simp [Complex.add_re, Complex.mul_re]

private theorem conjValue_complexVelocity_decomposition (u v : Space) :
    conjValue (complexAffineVelocity u + Complex.I • complexAffineVelocity v) =
      complexAffineVelocity u - Complex.I • complexAffineVelocity v := by
  apply PiLp.ext
  intro j
  change star ((u j : ℂ) + Complex.I * (v j : ℂ)) = (u j : ℂ) - Complex.I * (v j : ℂ)
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]

private theorem realComplexLinearValueMap_commutes_conj
    (A : C³ →L[ℂ] C³) (B : Space → Space)
    (hA : ∀ w, A (complexAffineVelocity w) = complexAffineVelocity (B w)) (v : C³) :
    A (conjValue v) = conjValue (A v) := by
  have h := congrArg A (complexVelocity_value_decomposition v)
  rw [map_add, map_smul, hA, hA] at h
  rw [conjValue_decomposition v, map_sub, map_smul, hA, hA]
  exact ((congrArg conjValue h).trans (conjValue_complexVelocity_decomposition _ _)).symm

private theorem realComplexLinearValueMap_commutes_real
    (A : C³ →L[ℂ] C³) (B : Space → Space)
    (hA : ∀ w, A (complexAffineVelocity w) = complexAffineVelocity (B w)) (v : C³) :
    A (complexAffineVelocity (complexPacketRealVelocity v)) =
      complexAffineVelocity (complexPacketRealVelocity (A v)) := by
  have h := congrArg A (complexVelocity_value_decomposition v)
  rw [map_add, map_smul, hA, hA] at h
  rw [hA, h, realPart_complexVelocity_decomposition]

/-- A constant affine metric map commutes with the physical real part. -/
theorem affineMetricLp_commutes_rootPacketRealProjection (F : Space ≃L[ℝ] Space) (u : Packet) :
    let L := (affineFrameInverseTranspose F).toContinuousLinearMap.compLpL 2 vol
    L (rootPacketRealProjection u) = rootPacketRealProjection (L u) := by
  intro L
  let A := (affineFrameInverseTranspose F).toContinuousLinearMap
  apply Lp.ext
  filter_upwards [coeFn_rootPacketRealProjection u, coeFn_rootPacketRealProjection (L u),
    A.coeFn_compLpL (p := 2) (μ := vol) u,
    A.coeFn_compLpL (p := 2) (μ := vol) (rootPacketRealProjection u)] with x hu hLu hv hw
  change (L u) x = A (u x) at hv
  change (L (rootPacketRealProjection u)) x = A (rootPacketRealProjection u x) at hw
  change (L (rootPacketRealProjection u)) x = (rootPacketRealProjection (L u)) x
  rw [hw, hLu, hv, hu]
  exact realComplexLinearValueMap_commutes_real A _ (affineFrameInverseTranspose_apply_real F) (u x)

theorem re_inner_affineMetric_rootPacketRealProjection_of_real_input
    (F : Space ≃L[ℝ] Space) (input masked : Packet) (u : V → Space)
    (hu : ∀ᵐ x ∂vol, input x = complexAffineVelocity (u x)) :
    let L := (affineFrameInverseTranspose F).toContinuousLinearMap.compLpL 2 vol
    (⟪L (rootPacketRealProjection masked), L input⟫_ℂ).re = (⟪L masked, L input⟫_ℂ).re := by
  intro L
  let A := (affineFrameInverseTranspose F).toContinuousLinearMap
  let w (x : V) := spatialTranspose F.symm.toContinuousLinearMap (u x)
  have hw : ∀ᵐ x ∂vol, (L input) x = complexAffineVelocity (w x) := by
    filter_upwards [hu, A.coeFn_compLpL (p := 2) (μ := vol) input] with x hx hL
    change (L input) x = A (input x) at hL
    rw [hL, hx]
    exact affineFrameInverseTranspose_apply_real F (u x)
  rw [affineMetricLp_commutes_rootPacketRealProjection F masked]
  calc
    (⟪rootPacketRealProjection (L masked), L input⟫_ℂ).re =
        (⟪L input, rootPacketRealProjection (L masked)⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    _ = (⟪L input, L masked⟫_ℂ).re :=
      re_inner_rootPacketRealProjection_of_real_input (L input) (L masked) w hw
    _ = _ := inner_re_symm (𝕜 := ℂ) _ _

theorem affineBesselLeraySymbol_neg_frequency (D : C³ ≃L[ℂ] C³) (ξ : V) (u : C³) :
    affineBesselLeraySymbol D (-ξ) u = affineBesselLeraySymbol D ξ u := by
  have hξ : affineFrequencyCovector (-ξ) = -affineFrequencyCovector ξ := by
    apply PiLp.ext
    intro j
    change (↑(-(ξ j) : ℝ) : ℂ) = -((ξ j : ℝ) : ℂ)
    exact Complex.ofReal_neg _
  rw [affineBesselLeraySymbol_apply, affineBesselLeraySymbol_apply, hξ, map_neg,
    inner_neg_left, norm_neg, neg_div, smul_neg, neg_smul, neg_neg]

private theorem affineBesselLeraySymbol_conjValue (F : Space ≃L[ℝ] Space) (ξ : V) (u : C³) :
    affineBesselLeraySymbol (affineFrameInverseTranspose F) ξ (conjValue u) =
      conjValue (affineBesselLeraySymbol (affineFrameInverseTranspose F) ξ u) :=
  realComplexLinearValueMap_commutes_conj (affineBesselLeraySymbol (affineFrameInverseTranspose F) ξ)
    (affineCovectorLeray F ξ.ofLp) (affineBesselLeraySymbol_apply_real F ξ) u

private theorem ae_fourier_rootPacketRealProjection_valueAverage
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K) :
    ∀ᵐ ξ ∂vol, (𝓕 (rootPacketRealProjection u) : Packet) ξ =
      (2 : ℂ)⁻¹ • ((𝓕 u : Packet) ξ + conjValue ((𝓕 u : Packet) (-ξ))) := by
  filter_upwards [ae_rootPacketRealProjection_fourier_of_packetFourierBand hK hu] with ξ hξ
  apply PiLp.ext
  intro i
  change (𝓕 (rootPacketRealProjection u) : Packet) ξ i =
    (2 : ℂ)⁻¹ * ((𝓕 u : Packet) ξ i + star ((𝓕 u : Packet) (-ξ) i))
  rw [hξ i, div_eq_inv_mul]

set_option maxHeartbeats 1700000 in
/-- The affine Leray symbol is real and even. Consequently its action on
    a compact-band packet commutes with taking the physical real part. -/
theorem affinePhysicalLeray_commutes_rootPacketRealProjection_of_band
    (F : Space ≃L[ℝ] Space) {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K) :
    let P := affinePhysicalLeray (affineFrameInverseTranspose F)
    P (rootPacketRealProjection u) = rootPacketRealProjection (P u) := by
  intro P
  let D := affineFrameInverseTranspose F
  have hPuBand : P u ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand D K hu
  have hP (v : Packet) :
      ∀ᵐ ξ ∂vol, (𝓕 (P v) : Packet) ξ = affineBesselLeraySymbol D ξ ((𝓕 v : Packet) ξ) := by
    change ∀ᵐ ξ ∂vol, (𝓕 (affinePhysicalLeray D v) : Packet) ξ =
      affineBesselLeraySymbol D ξ ((𝓕 v : Packet) ξ)
    rw [fourier_affinePhysicalLeray]
    exact coeFn_affineBesselLerayCoordinate D (𝓕 v)
  apply (Lp.fourierTransformₗᵢ V C³).injective
  apply Lp.ext
  filter_upwards [hP u, hP (rootPacketRealProjection u),
    (volume : Measure V).measurePreserving_neg.quasiMeasurePreserving.ae (hP u),
    ae_fourier_rootPacketRealProjection_valueAverage hK hu,
    ae_fourier_rootPacketRealProjection_valueAverage hK hPuBand] with ξ hξ hR hNeg hAvg hPAvg
  change (𝓕 (P (rootPacketRealProjection u)) : Packet) ξ =
    (𝓕 (rootPacketRealProjection (P u)) : Packet) ξ
  change (𝓕 (P u) : Packet) (-ξ) = affineBesselLeraySymbol D (-ξ) ((𝓕 u : Packet) (-ξ)) at hNeg
  rw [hR, hAvg, hPAvg, hξ, hNeg, map_smul, map_add, affineBesselLeraySymbol_neg_frequency]
  exact congrArg (fun v : C³ => (2 : ℂ)⁻¹ • (affineBesselLeraySymbol D ξ ((𝓕 u : Packet) ξ) + v))
    (affineBesselLeraySymbol_conjValue F ξ ((𝓕 u : Packet) (-ξ)))

end NavierStokes
