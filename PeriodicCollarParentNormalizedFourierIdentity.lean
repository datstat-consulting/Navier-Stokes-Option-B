import PeriodicCollarParentAffineFourierCovariance
import PeriodicCollarParentNormalizedFourierDerivatives

open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem terminalAtomFrequencyDilation_chartPhysicalFrequency
    (scale : ℝ) (F : Space ≃L[ℝ] Space) (z : GridPhase) (ξ : V) :
    terminalAtomFrequencyDilation z (terminalChartPhysicalFrequency scale F ξ) =
      terminalAtomNormalizedFrequency scale F z ξ := by
  simp only [terminalAtomFrequencyDilation, terminalChartPhysicalFrequency, ContinuousLinearEquiv.smul_apply,
    Units.val_mk0, ContinuousLinearEquiv.apply_symm_apply, terminalAtomNormalizedFrequency,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_smul]
  rw [div_eq_mul_inv, mul_comm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
private theorem phase_mul_terminalAtomContinuumFourierProfile_eq_centered
    (z : GridPhase) (anchor center : Space) (i j : Fin 3) (η : V) :
    let t := terminalAtomFrequencyDilation z η
    (𝐞 ⟪chart.symm center, η⟫_ℝ : ℂ) * periodicTerminalAtomContinuumFourierProfile z anchor i j t =
      terminalCenteredAtomFourierProfile z anchor center i j t := by
  intro t
  let R := periodicDyadicScale z.1
  let q : Space := fun l => (z.2.2 l : ℝ) / R
  let amp : ℂ := (periodicConvectionGridAmplitude z.1 * R / periodicGaussianNormalization R : ℝ)
  let u : ℂ := terminalGradientGaussianProfile i j q t
  let c := ⟪chart.symm center, η⟫_ℝ
  let phaseA := Complex.exp (-frequencyUnit * ∑ l : Fin 3, (R : ℂ) * (t l : ℂ) * (anchor l : ℂ))
  let phaseC := terminalCenteredFrequencyPhase (R • (anchor - center)) t
  change (𝐞 c : ℂ) * (amp * u * phaseA) = amp • (u * phaseC)
  have hR : 0 < R := periodicDyadicScale_pos z.1
  have ht (l : Fin 3) : R * t l = (chart η l : ℝ) := by
    change R * (R⁻¹ * chart η l) = _
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  have hInner : (c : ℂ) = ∑ l : Fin 3, (R : ℂ) * (t l : ℂ) * (center l : ℂ) := by
    simp only [c, PiLp.inner_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Complex.ofReal_mul, ht l]
    change (↑(chart η l * center l) : ℂ) = _
    exact Complex.ofReal_mul _ _
  have hPhase : (𝐞 c : ℂ) * phaseA = phaseC := by
    change (𝐞 c : ℂ) * Complex.exp (-frequencyUnit * ∑ l : Fin 3, (R : ℂ) * (t l : ℂ) * (anchor l : ℂ)) = _
    rw [Real.fourierChar_apply]
    change Complex.exp ((↑(2 * Real.pi * c) : ℂ) * Complex.I) *
      Complex.exp (-frequencyUnit * ∑ l : Fin 3, (R : ℂ) * (t l : ℂ) * (anchor l : ℂ)) = _
    rw [← Complex.exp_add]
    dsimp only [phaseC, terminalCenteredFrequencyPhase]
    congr 1
    push_cast
    rw [hInner]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Complex.ofReal_mul, Complex.ofReal_sub, frequencyUnit,
      Finset.mul_sum, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [smul_eq_mul, ← hPhase]
  ring

/-- The Fourier transform of the exact scalar chart realization is the
    derivative-controlled normalized profile of the same sampled collar.
    Both the center and the inverse frame are fixed before this identity. -/
theorem fourier_terminalChartSchwartzComponent_eq_normalizedContinuumFourierProfile
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (F : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1) (center : Space)
    (H : Finset GridPhase) (a : OwnershipInputPacketIndex → ℂ) (i : Fin 3) (ψ : 𝓢(V, ℂ))
    (hProfile : ∀ η, (𝓕 ψ : 𝓢(V, ℂ)) η = periodicCollarParentContinuumFourierProfile H a
      (fun z => centeredTorusPointLift center (periodicPacketGridPoint z.2.1)) i η) (ξ : V) :
    (𝓕 (terminalChartSchwartzComponent scale F center ψ) : 𝓢(V, ℂ)) ξ =
      periodicCollarParentNormalizedContinuumFourierProfile (scale : ℝ) F center H a i ξ := by
  rw [fourier_terminalChartSchwartzComponent scale hscale F hdet center ψ ξ]
  rw [hProfile]
  simp only [periodicCollarParentContinuumFourierProfile, periodicCollarParentNormalizedContinuumFourierProfile,
    mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← terminalAtomFrequencyDilation_chartPhysicalFrequency, ← phase_mul_terminalAtomContinuumFourierProfile_eq_centered]
  ring

#print axioms fourier_terminalChartSchwartzComponent_eq_normalizedContinuumFourierProfile

end NavierStokes
