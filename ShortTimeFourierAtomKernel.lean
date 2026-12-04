import ShortTimeFourierAtoms
import RootBesselTranslation

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol

/-- Fourier translation of the translated window gives the spectrum of the
coherent atom. -/
noncomputable def shortTimeFourierAtomSpectrum (ψ : 𝓢(V, ℂ)) (z : V × V) : 𝓢(V, ℂ) :=
  rootSchwartzTranslation (-z.2) (𝓕 (rootSchwartzTranslation (-z.1) ψ))

theorem shortTimeFourierAtomSpectrum_apply (ψ : 𝓢(V, ℂ)) (z : V × V) (ξ : V) :
    shortTimeFourierAtomSpectrum ψ z ξ =
      (𝐞 (-⟪z.1, ξ - z.2⟫_ℝ) : ℂ) * (𝓕 ψ : 𝓢(V, ℂ)) (ξ - z.2) := by
  rw [shortTimeFourierAtomSpectrum, rootSchwartzTranslation_apply, fourier_rootSchwartzTranslation]
  simp only [rootTranslationFourierPhase, inner_neg_left, smul_eq_mul, sub_eq_add_neg]

/-- The coherent spectrum is jointly smooth in the phase centre and the
output frequency. -/
theorem contDiff_shortTimeFourierAtomSpectrum (ψ : 𝓢(V, ℂ)) :
    ContDiff ℝ ∞ (fun s : (V × V) × V => shortTimeFourierAtomSpectrum ψ s.1 s.2) := by
  simp only [shortTimeFourierAtomSpectrum_apply, Real.fourierChar_apply]
  have hCenter : ContDiff ℝ ∞ (fun s : (V × V) × V => s.1.1) := by fun_prop
  have hFrequency : ContDiff ℝ ∞ (fun s : (V × V) × V => s.2 - s.1.2) := by fun_prop
  have hInner : ContDiff ℝ ∞ (fun s : (V × V) × V => 2 * Real.pi * -⟪s.1.1, s.2 - s.1.2⟫_ℝ) :=
    contDiff_const.mul (hCenter.inner ℝ hFrequency).neg
  have hPhase : ContDiff ℝ ∞ (fun s : (V × V) × V =>
      Complex.exp (↑(2 * Real.pi * -⟪s.1.1, s.2 - s.1.2⟫_ℝ) * Complex.I)) :=
    ((Complex.ofRealCLM.contDiff.comp hInner).mul contDiff_const).cexp
  exact hPhase.mul ((𝓕 ψ : 𝓢(V, ℂ)).smooth'.comp hFrequency)

theorem shortTimeFourierAtomSpectrum_toLp (ψ : 𝓢(V, ℂ)) (z : V × V) :
    (shortTimeFourierAtomSpectrum ψ z).toLp 2 vol = (𝓕 (shortTimeFourierAtom ψ z) : Signal) := by
  let W := rootSchwartzTranslation (-z.1) ψ
  let G := shortTimeFourierAtomSpectrum ψ z
  have hInverse (x : V) : (𝓕⁻ G : 𝓢(V, ℂ)) x = (𝐞 ⟪x, z.2⟫_ℝ : ℂ) * ψ (x - z.1) := by
    change (𝓕 (rootSchwartzTranslation (-z.2) (𝓕 W)) : 𝓢(V, ℂ)) (-x) = _
    have hReflection : (𝓕 (𝓕 W) : 𝓢(V, ℂ)) (-x) = W x := by
      have h : (𝓕⁻ (𝓕 W : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) = W := FourierTransform.fourierInv_fourier_eq W
      exact congrArg (fun f : 𝓢(V, ℂ) => f x) h
    rw [fourier_rootSchwartzTranslation, hReflection]
    simp only [W, rootSchwartzTranslation_apply, rootTranslationFourierPhase, inner_neg_left,
      inner_neg_right, neg_neg, real_inner_comm, smul_eq_mul, sub_eq_add_neg]
  have hAtom : (𝓕⁻ G : 𝓢(V, ℂ)).toLp 2 vol = shortTimeFourierAtom ψ z := by
    apply Lp.ext
    filter_upwards [(𝓕⁻ G : 𝓢(V, ℂ)).coeFn_toLp 2 vol, ae_shortTimeFourierAtom_eq_fourierChar ψ z]
      with x hx hz
    rw [hx, hInverse, hz]
  rw [← hAtom, SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]

/-- The modulation support is the difference of the velocity band and
    the window's Fourier support. This support has no center restriction. -/
theorem ae_shortTimeFourierIsometry_eq_zero_outside_modulation
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    (u : Signal) {Ku Kψ : Set V}
    (hu : ∀ᵐ ξ ∂vol, ξ ∉ Ku → (𝓕 u : Signal) ξ = 0)
    (hWindow : ∀ ξ ∉ Kψ, (𝓕 ψ : 𝓢(V, ℂ)) ξ = 0) :
    ∀ᵐ z ∂(Measure.prod vol vol), z.2 ∉ (fun x : V × V => x.1 - x.2) '' (Ku ×ˢ Kψ) →
      shortTimeFourierIsometry ψ hψ u z = 0 := by
  filter_upwards [ae_shortTimeFourierIsometry_eq_inner_atom ψ hψ u] with z hz hOutside
  rw [hz, ← (Lp.fourierTransformₗᵢ V ℂ).inner_map_map]
  change ⟪(𝓕 (shortTimeFourierAtom ψ z) : Signal), (𝓕 u : Signal)⟫_ℂ = 0
  rw [← shortTimeFourierAtomSpectrum_toLp, L2.inner_def]
  calc
    _ = ∫ ξ : V, (0 : ℂ) ∂vol := by
      apply integral_congr_ae
      filter_upwards [hu, (shortTimeFourierAtomSpectrum ψ z).coeFn_toLp 2 vol] with ξ hξ hAtom
      by_cases hInside : ξ ∈ Ku
      · have hOff : ξ - z.2 ∉ Kψ := fun hIn => hOutside
          ⟨(ξ, ξ - z.2), ⟨hInside, hIn⟩, sub_sub_cancel _ _⟩
        rw [hAtom, shortTimeFourierAtomSpectrum_apply, hWindow _ hOff, mul_zero, inner_zero_left]
      · rw [hξ hInside, inner_zero_right]
    _ = 0 := by simp

end NavierStokes
