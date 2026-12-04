import AffineMovingBesselAntiWick
import RootChannelEnergy

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol

/-- Fourier band selection in the pulled-back chart uses the inverse
    adjoint frame on the frequency argument. -/
theorem rootFourierBand_affinePullback
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (p pRoot : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hpRoot : Measurable pRoot) (hbRoot : ∀ ξ, |pRoot ξ| ≤ 1)
    (hSelected : ∀ ξ, pRoot ξ = p (A.symm.toContinuousLinearMap.adjoint ξ)) (u : Signal) :
    let hA := affine_measurePreserving_of_det_one A hdet
    rootFourierBand pRoot hpRoot hbRoot (Lp.compMeasurePreserving A hA u) =
      Lp.compMeasurePreserving A hA (rootFourierBand p hp hb u) := by
  intro hA
  let η := A.symm.toContinuousLinearMap.adjoint
  have hη := affine_inverse_adjoint_measurePreserving_of_det_one A hdet
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  apply Lp.ext
  have hu := ae_fourier_rootFourierBand hp hb u
  have hcomp := hu.comp_tendsto hη.quasiMeasurePreserving.tendsto_ae
  change (𝓕 (rootFourierBand pRoot hpRoot hbRoot (Lp.compMeasurePreserving A hA u)) : Signal) =ᵐ[vol]
    (𝓕 (Lp.compMeasurePreserving A hA (rootFourierBand p hp hb u)) : Signal)
  rw [fourierLp_affine_pullback A hA hη (rootFourierBand p hp hb u)]
  have hleft := ae_fourier_rootFourierBand hpRoot hbRoot (Lp.compMeasurePreserving A hA u)
  rw [fourierLp_affine_pullback A hA hη u] at hleft
  filter_upwards [hleft, Lp.coeFn_compMeasurePreserving (𝓕 u : Signal) hη,
    Lp.coeFn_compMeasurePreserving (𝓕 (rootFourierBand p hp hb u) : Signal) hη, hcomp]
    with ξ h₁ h₂ h₃ h₄
  change (𝓕 (rootFourierBand p hp hb u) : Signal) (η ξ) = (p (η ξ) : ℂ) * (𝓕 u : Signal) (η ξ) at h₄
  rw [h₁, h₂, h₃]
  change (pRoot ξ : ℂ) * (𝓕 u : Signal) (η ξ) = (𝓕 (rootFourierBand p hp hb u) : Signal) (η ξ)
  rw [h₄, hSelected]

/-- A banded anti-Wick contribution is conjugated by the determinant-one
    spatial frame when its window, mask and outer symbol are transported. -/
theorem rootBandedChannel_affinePullback
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (p pRoot : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hpRoot : Measurable pRoot) (hbRoot : ∀ ξ, |pRoot ξ| ≤ 1)
    (hSelected : ∀ ξ, pRoot ξ = p (A.symm.toContinuousLinearMap.adjoint ξ))
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    (a : V × V → ℝ) (ha : Measurable a) (hab : ∀ z, |a z| ≤ 1) (u : Signal) :
    let U := Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet) (E := ℂ) (p := 2)
    let B := rootFourierBand p hp hb
    let BRoot := rootFourierBand pRoot hpRoot hbRoot
    let κ := transportedPhase A
    let hκ := measurePreserving_transportedPhase A hdet
    BRoot (shortTimeAntiWick (transportedWindow A ψ) (transportedWindow_normalized ψ hψ A hdet)
      (a ∘ κ) (ha.comp hκ.measurable) (fun z => hab (κ z)) (BRoot (U u))) =
      U (B (shortTimeAntiWick ψ hψ a ha hab (B u))) := by
  intro U B BRoot κ hκ
  let Q := shortTimeAntiWick ψ hψ a ha hab
  let QRoot := shortTimeAntiWick (transportedWindow A ψ) (transportedWindow_normalized ψ hψ A hdet)
      (a ∘ κ) (ha.comp hκ.measurable) (fun z => hab (κ z))
  have hB (w : Signal) : BRoot (U w) = U (B w) :=
    rootFourierBand_affinePullback A hdet p pRoot hp hb hpRoot hbRoot hSelected w
  have hQ (w : Signal) : QRoot (U w) = U (Q w) :=
    shortTimeAntiWick_transported_apply ψ hψ A hdet ha hab w
  change BRoot (QRoot (BRoot (U u))) = U (B (Q (B u)))
  rw [hB, hQ, hB]

end NavierStokes
