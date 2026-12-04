import RootShortTimeFourierTranslation
import AffineBesselTime

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L²" F:max => Lp F 2 vol

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Spatial translation of a Schwartz field acts by the unit Fourier phase. -/
theorem fourier_rootSchwartzTranslation (c : V) (f : 𝓢(V, F)) (ξ : V) :
    (𝓕 (rootSchwartzTranslation c f) : 𝓢(V, F)) ξ =
      rootTranslationFourierPhase c (0, ξ) • (𝓕 f : 𝓢(V, F)) ξ := by
  let J (x : V) : F := (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) • f x
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  simp only [Circle.smul_def]
  change _ = rootTranslationFourierPhase c (0, ξ) • ∫ x : V, J x
  calc
    _ = ∫ x : V, rootTranslationFourierPhase c (0, ξ) • J (x + c) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp only [J, rootSchwartzTranslation_apply, smul_smul]
      exact congrArg (fun a : ℂ => a • f (x + c)) (rootTranslationFourierPhase_mul_shift c x (0, ξ)).symm
    _ = rootTranslationFourierPhase c (0, ξ) • (∫ x : V, J (x + c)) := integral_smul _ _
    _ = _ := congrArg (rootTranslationFourierPhase c (0, ξ) • ·) (integral_add_right_eq_self J c)

theorem ae_fourier_toLp_rootSchwartzTranslation (c : V) (f : 𝓢(V, F)) :
    ((𝓕 ((rootSchwartzTranslation c f).toLp 2 vol) : L² F) : V → F) =ᵐ[vol]
      fun ξ => rootTranslationFourierPhase c (0, ξ) • (𝓕 (f.toLp 2 vol) : L² F) ξ := by
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (rootSchwartzTranslation c f) : 𝓢(V, F)).coeFn_toLp 2 vol,
    (𝓕 f : 𝓢(V, F)).coeFn_toLp 2 vol] with ξ h₁ h₂
  rw [h₁, h₂, fourier_rootSchwartzTranslation]

/-- The translated negative Bessel coordinate is represented by the same
    Fourier weight applied to the translated spectrum. -/
theorem ae_negativeBesselSnapshot_rootSchwartzTranslation
    (s : ℝ) (hs : 0 ≤ s) (c : V) (f : 𝓢(V, F)) :
    (negativeBesselSnapshot s hs ((rootSchwartzTranslation c f).toLp 2 vol) : V → F) =ᵐ[vol]
      fun ξ => annularSobolevWeight (-s) ξ •
        (rootTranslationFourierPhase c (0, ξ) • (𝓕 (f.toLp 2 vol) : L² F) ξ) := by
  filter_upwards [represents_negativeBesselSnapshot s hs ((rootSchwartzTranslation c f).toLp 2 vol),
    ae_fourier_toLp_rootSchwartzTranslation c f] with ξ h₁ h₂
  rw [h₁, h₂]

/-- The unit translation phase preserves the norm of the negative Bessel coordinate. -/
theorem norm_negativeBesselSnapshot_rootSchwartzTranslation
    (s : ℝ) (hs : 0 ≤ s) (c : V) (f : 𝓢(V, F)) :
    ‖negativeBesselSnapshot s hs ((rootSchwartzTranslation c f).toLp 2 vol)‖ =
      ‖negativeBesselSnapshot s hs (f.toLp 2 vol)‖ := by
  let z := negativeBesselSnapshot s hs (f.toLp 2 vol)
  let z' := negativeBesselSnapshot s hs ((rootSchwartzTranslation c f).toLp 2 vol)
  have h : ∀ᵐ ξ ∂vol, ‖z' ξ‖ = ‖z ξ‖ := by
    filter_upwards [ae_negativeBesselSnapshot_rootSchwartzTranslation s hs c f,
      represents_negativeBesselSnapshot s hs (f.toLp 2 vol)] with ξ h₁ h₂
    change z' ξ = _ at h₁
    change z ξ = _ at h₂
    rw [h₁, h₂, norm_smul, norm_smul, norm_smul, norm_rootTranslationFourierPhase, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hξ => hξ.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hξ => hξ.ge))

end NavierStokes
