import AffineCoreQuadraticStage
import RootCoreResidualSigns

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3000 in
/-- The localized core equation read in order minus three, with each of
    the thirteen terms given its sign by the projected momentum equation. -/
theorem affineCoreEquation_thirteen_signedResiduals_of_maskedMomentum
    (P : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (m : ℕ)
    (v dv dw dy dc low high shell pressure : Packet)
    (hmomentum :
      let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet G m
      Q (dv + affineBesselConvectionL1 G gInv v v) = Q (low + high + shell + pressure))
    (hlinear : dw = dy + dc) :
    let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet G m
    let B := affineBesselConvectionL1 G gInv
    let w := transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ v
    let z := v - w
    let y := affineAnnularVelocity p w
    let c := w - y
    let e₁ := P (dw - Q dv)
    let e₂ := P (Q (B w w) - B w w)
    let e₃ := P (Q (B w z))
    let e₄ := P (Q (B z w))
    let e₅ := P (Q (B z z))
    let e₆ := P (Q low)
    let e₇ := P (Q high)
    let e₈ := P (Q shell)
    let e₉ := P (Q pressure)
    let e₁₀ := P dc
    let e₁₁ := P (B y c)
    let e₁₂ := P (B c y)
    let e₁₃ := P (B c c)
    P (dy + B y y) = e₁ - e₂ - e₃ - e₄ - e₅ + e₆ + e₇ + e₈ + e₉ - e₁₀ - e₁₁ - e₁₂ - e₁₃ := by
  intro Q B w z y c e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃
  have h := affineCoreEquation_of_maskedLocalizedMomentum P p ψ hψ A hdet G gInv m
    v dv dw dy dc low high shell pressure hmomentum hlinear
  change P (dy + B y y) = _ at h
  refine h.trans ?_
  dsimp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃]
  change P (dw - Q dv) + (P (Q low) + P (Q high) + P (Q shell) + P (Q pressure)) - P dc -
    (P (Q (B w w) - B w w) + P (Q (B w z + B z w + B z z)) + P (B y c + B c y + B c c)) = _
  simp only [map_add]
  abel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3000 in
/-- Apply the thirteen-term identity to localized momentum before masking. -/
theorem affineCoreEquation_thirteen_signedResiduals
    (P : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (m : ℕ)
    (v dv dw dy dc low high shell pressure : Packet)
    (hmomentum : dv + affineBesselConvectionL1 G gInv v v = low + high + shell + pressure)
    (hlinear : dw = dy + dc) :
    let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet G m
    let B := affineBesselConvectionL1 G gInv
    let w := transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ v
    let z := v - w
    let y := affineAnnularVelocity p w
    let c := w - y
    let e₁ := P (dw - Q dv)
    let e₂ := P (Q (B w w) - B w w)
    let e₃ := P (Q (B w z))
    let e₄ := P (Q (B z w))
    let e₅ := P (Q (B z z))
    let e₆ := P (Q low)
    let e₇ := P (Q high)
    let e₈ := P (Q shell)
    let e₉ := P (Q pressure)
    let e₁₀ := P dc
    let e₁₁ := P (B y c)
    let e₁₂ := P (B c y)
    let e₁₃ := P (B c c)
    P (dy + B y y) = e₁ - e₂ - e₃ - e₄ - e₅ + e₆ + e₇ + e₈ + e₉ - e₁₀ - e₁₁ - e₁₂ - e₁₃ :=
  affineCoreEquation_thirteen_signedResiduals_of_maskedMomentum P p ψ hψ A hdet G gInv m
    v dv dw dy dc low high shell pressure (congrArg _ hmomentum) hlinear

end NavierStokes
