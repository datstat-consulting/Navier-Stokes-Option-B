import PeriodicCoreMixedPairing
import PeriodicCoreUnfilteredEquation

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The complete unfiltered convection in the section is exactly the
    physical Fourier-source pairing with the section adjoint profile. -/
theorem SolvesOn.real_inner_periodicCoreUnfilteredForcing_eq_source
    {T ν scale origin τ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (z : PeriodicCoreEnergySpace O) :
    let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let G := periodicFullConvectionSourceTest hscale O hO (periodicCoreSourceProfile O scale z)
    ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O c c)), z⟫_ℝ =
      (⟪G, normalizedFourierSourceAt hu hscale origin τ⟫_ℂ).re := by
  intro c G
  rw [real_inner_periodicCoreMixedModes_eq_pairing, periodicBandPairing_eq_inner]
  exact congrArg Complex.re (hu.inner_periodicFullConvectionSourceTest_normalizedFourierSourceAt
    hν hmean hscale ht O hO (periodicCoreSourceProfile O scale z)
      (fun k _ => waveDot_periodicCoreSourceProfile O scale z k)).symm

/-- The full-source test has a section-size-independent norm bound in the
    normalized Fourier-source space. -/
theorem norm_periodicCoreUnfilteredSourceTest_le {scale R : ℝ}
    (hscale : 0 < scale) (hR : 0 ≤ R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) (z : PeriodicCoreEnergySpace O) :
    ‖periodicFullConvectionSourceTest hscale O hO (periodicCoreSourceProfile O scale z)‖ ≤
      Real.sqrt (360 * R) * ‖z‖ := by
  have h := norm_sq_periodicFullConvectionSourceTest_le_of_output_band hscale hR O hO
    (periodicCoreSourceProfile O scale z) hhi (periodicCoreSourceProfile_energy_le hscale O z)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h.trans_eq (by ring)

end NavierStokes
