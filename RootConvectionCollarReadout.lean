import AffineCoreQuadraticResidual
import RootForceFourierMultiplier
import RootStressForceLowModes

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "StressTwo" => Lp ComplexPressureStress 2 vol

/-- The exact spatial stress gives the same convection in order
    minus three and in the order used to transport the child force. -/
theorem ae_affineBesselStressDivergence_eq_reweighted_convectionL1
    {s : ℝ} (hs : 1 ≤ s) (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³)
    (w : Packet) (T : StressTwo)
    (hT : (velocityPressureStressL1 w (gInv.compLpL 2 vol w) : V → ComplexPressureStress) =ᵐ[vol]
      (T : V → ComplexPressureStress)) :
    ∀ᵐ ξ ∂vol, affineBesselStressDivergence G s hs T ξ =
      annularSobolevWeight (3 - s) ξ • affineBesselConvectionL1 G gInv w w ξ := by
  have h₃ : affineBesselConvectionL1 G gInv w w = affineBesselStressDivergence G 3 (by norm_num) T :=
    affineBesselStressDivergenceL1_eq_of_ae G _ T hT
  rw [h₃]
  exact ae_affineBesselStressDivergence_reweight G hs (by norm_num : (1 : ℝ) ≤ 3) T

/-- A collar force reconstructed from the order-minus-s stress has
    the cutoff of the original order-minus-three core convection as
    its exact order-minus-three coordinate. -/
theorem negativeBesselSnapshot_three_eq_projected_affineBesselConvectionL1
    {s : ℝ} (hs : 1 ≤ s) (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³)
    (w : Packet) (T : StressTwo)
    (hT : (velocityPressureStressL1 w (gInv.compLpL 2 vol w) : V → ComplexPressureStress) =ᵐ[vol]
      (T : V → ComplexPressureStress))
    {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Packet)
    (hu : negativeBesselSnapshot s (zero_le_one.trans hs) u =
      rootVectorFrequencyMultiplier p hp hb (affineBesselStressDivergence G s hs T)) :
    negativeBesselSnapshot 3 (by norm_num) u =
      rootVectorFrequencyMultiplier p hp hb (affineBesselConvectionL1 G gInv w w) := by
  let F₃ := affineBesselConvectionL1 G gInv w w
  let Fs := affineBesselStressDivergence G s hs T
  apply Lp.ext
  have hRep := represents_negativeBesselSnapshot s (zero_le_one.trans hs) u
  rw [hu] at hRep
  filter_upwards [represents_negativeBesselSnapshot (F := C³) 3 (by norm_num) u, hRep,
    coeFn_rootVectorFrequencyMultiplier hp hb F₃, coeFn_rootVectorFrequencyMultiplier hp hb Fs,
    ae_affineBesselStressDivergence_eq_reweighted_convectionL1 hs G gInv w T hT]
    with ξ h₃ hsRep hp₃ hpS hStress
  change negativeBesselSnapshot 3 (by norm_num) u ξ = rootVectorFrequencyMultiplier p hp hb F₃ ξ
  apply smul_right_injective C³ (annularSobolevWeight_pos (3 - s) ξ).ne'
  change annularSobolevWeight (3 - s) ξ • negativeBesselSnapshot 3 (by norm_num) u ξ =
    annularSobolevWeight (3 - s) ξ • rootVectorFrequencyMultiplier p hp hb F₃ ξ
  calc
    _ = annularSobolevWeight (-s) ξ • (𝓕 u : Packet) ξ := by
      rw [h₃]
      apply PiLp.ext
      intro i
      change annularSobolevWeight (3 - s) ξ •
          (annularSobolevWeight (-3) ξ • ((𝓕 u : Packet) ξ).ofLp i) =
        annularSobolevWeight (-s) ξ • ((𝓕 u : Packet) ξ).ofLp i
      simp only [Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← annularSobolevWeight_add,
        show (3 - s) + -3 = -s by ring]
    _ = rootVectorFrequencyMultiplier p hp hb Fs ξ := hsRep.symm
    _ = (p ξ : ℂ) • (annularSobolevWeight (3 - s) ξ • F₃ ξ) := by
      rw [hpS]
      exact congrArg ((p ξ : ℂ) • ·) hStress
    _ = _ := by rw [hp₃, smul_comm]

end NavierStokes
