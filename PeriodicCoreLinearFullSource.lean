import PeriodicCoreLinearAdjoint
import PeriodicCoreUnfilteredSource

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 4000000 in
/-- A charged linear residual transposes to a reset endpoint or a pairing
    with the full normalized Fourier source, with a uniform test bound. -/
theorem SolvesOn.periodicCoreLinearResidual_endpoint_or_fullSource
    {T ν scale origin r s δ R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hδ : 0 < δ) (hR : 0 ≤ R)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (φ z : ℝ → PeriodicCoreEnergySpace O) (j : Fin 2) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let A := periodicCoreEnergyViscosity O ν scale
    let x (t : ℝ) := E (fun k => c t k)
    let B (t : ℝ) := periodicCoreLinearResidualOperator O ν scale (P t) (P' t) j
    let f (t : ℝ) := E (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c t) (c t)))
    let Rj (t : ℝ) := E (periodicCoreResidualModes ν scale (P t) (P' t) (c t)
      (periodicCoreLinearResidualIndex j))
    let G (t : ℝ) := periodicFullConvectionSourceTest hscale O hO (periodicCoreSourceProfile O scale (z t))
    let F (t : ℝ) := normalizedFourierSourceAt hu hscale origin t
    (∀ t ∈ I, HasDerivWithinAt z (A.adjoint (z t) - (B t).adjoint (φ t)) I t) →
    z b = 0 →
    IntervalIntegrable (fun t => ⟪f t, z t⟫_ℝ) volume a b →
    IntervalIntegrable (fun t => ⟪Rj t, φ t⟫_ℝ) volume a b →
    δ ≤ |∫ t in a..b, ⟪Rj t, φ t⟫_ℝ| →
    (δ / 2 ≤ |⟪x a, z a⟫_ℝ| ∨ δ / 2 ≤ |∫ t in a..b, (⟪G t, F t⟫_ℂ).re|) ∧
      (∀ t, ‖G t‖ ≤ Real.sqrt (360 * R) * ‖z t‖) := by
  intro a b I c E A x B f Rj G F hz hterminal hf hRint hcharge
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have heq : (∫ t in a..b, ⟪f t, z t⟫_ℝ) = ∫ t in a..b, (⟪G t, F t⟫_ℂ).re := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have htreg := physicalTime_mem_Ico hscale.ne' hr hs ht
    exact hu.real_inner_periodicCoreUnfilteredForcing_eq_source hν hmean hscale htreg O hO (z t)
  have hchoice := hu.periodicCoreLinearResidual_endpoint_or_source (origin := origin)
    hν hscale hr hrs hs hδ O P P' φ z j hz hterminal hf hRint hcharge
  rw [heq] at hchoice
  exact ⟨hchoice, fun t => norm_periodicCoreUnfilteredSourceTest_le hscale hR O hO hhi (z t)⟩

end NavierStokes
