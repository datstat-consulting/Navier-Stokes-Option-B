import PeriodicCoreLinearFullSource
import PeriodicCoreLinearResidualContinuity
import AnnularForcedAdjointExistence
import AnnularForcedAdjointUniform

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 6000000 in
/-- Construct the forced adjoint for either linear core residual and
    transpose a charge to the reset endpoint or the full Fourier source. -/
theorem SolvesOn.exists_periodicCoreLinearResidual_adjoint_conversion
    {T ν scale origin r s δ ρ R M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (φ : ℝ → PeriodicCoreEnergySpace O) (j : Fin 2) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let A := periodicCoreEnergyViscosity O ν scale
    let x (t : ℝ) := E (fun k => c t k)
    let B (t : ℝ) := periodicCoreLinearResidualOperator O ν scale (P t) (P' t) j
    let g (t : ℝ) := (B t).adjoint (φ t)
    let Rj (t : ℝ) := E (periodicCoreResidualModes ν scale (P t) (P' t) (c t)
      (periodicCoreLinearResidualIndex j))
    let κ := ν * ρ ^ 2
    ContinuousOn P I → ContinuousOn P' I → ContinuousOn φ I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    δ ≤ |∫ t in a..b, ⟪Rj t, φ t⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O,
      z b = 0 ∧ (∀ t ∈ I, HasDerivWithinAt z (A.adjoint (z t) - g t) I t) ∧
      (∀ t ∈ I, ‖g t‖ ≤ (M + 2 * (ν * R ^ 2)) * ‖φ t‖) ∧
      (∀ t ∈ I, ‖z t‖ ^ 2 ≤ κ⁻¹ * ∫ q in a..b, ‖g q‖ ^ 2) ∧
      κ * (∫ q in a..b, ‖z q‖ ^ 2) ≤ κ⁻¹ * (∫ q in a..b, ‖g q‖ ^ 2) ∧
      (∀ t ∈ I, ‖z t‖ ^ 2 ≤ κ⁻¹ * (M + 2 * (ν * R ^ 2)) ^ 2 * ∫ q in a..b, ‖φ q‖ ^ 2) ∧
      κ * (∫ q in a..b, ‖z q‖ ^ 2) ≤ κ⁻¹ * (M + 2 * (ν * R ^ 2)) ^ 2 * ∫ q in a..b, ‖φ q‖ ^ 2 ∧
      (δ / 2 ≤ |⟪x a, z a⟫_ℝ| ∨
        δ / 2 ≤ |∫ t in a..b,
          (⟪periodicFullConvectionSourceTest hscale O hO (periodicCoreSourceProfile O scale (z t)),
            normalizedFourierSourceAt hu hscale origin t⟫_ℂ).re|) ∧
      (∀ t, ‖periodicFullConvectionSourceTest hscale O hO (periodicCoreSourceProfile O scale (z t))‖ ≤
        Real.sqrt (360 * R) * ‖z t‖) := by
  intro a b I c E A x B g Rj κ hP hP' hφ hbound hcharge
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hB : ContinuousOn B I := continuousOn_periodicCoreLinearResidualOperator O ν scale hP hP' j
  have hg : ContinuousOn g I :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hB).clm_apply hφ
  obtain ⟨z, hterminal, hz⟩ := exists_backward_forced_annular_adjoint hab (fun _ => A) g continuousOn_const hg
  have hzc : ContinuousOn z I := fun t ht => (hz t ht).continuousWithinAt
  have hforcing := hu.periodicCoreLinearResidual_pairings_intervalIntegrable (origin := origin)
    hscale hr hrs hs O P P' φ z j hP hP' hφ hzc
  have henergy := annular_forced_adjoint_uniform_energy hab hκ (fun _ => A) g z continuousOn_const hg
    (fun _ _ => periodicCoreEnergyViscosity_coercive hν.le hscale hρ.le O hlo) hz hterminal
  have hgBound (t : ℝ) (ht : t ∈ I) : ‖g t‖ ≤ (M + 2 * (ν * R ^ 2)) * ‖φ t‖ := by
    calc
      _ ≤ ‖(B t).adjoint‖ * ‖φ t‖ := ((B t).adjoint).le_opNorm (φ t)
      _ = ‖B t‖ * ‖φ t‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (norm_periodicCoreLinearResidualOperator_le hν.le hscale hM O hhi (P t) (P' t)
          (hbound t ht).1 (hbound t ht).2 j) (norm_nonneg _)
  have hgIntegral : (∫ t in a..b, ‖g t‖ ^ 2) ≤
      (M + 2 * (ν * R ^ 2)) ^ 2 * ∫ t in a..b, ‖φ t‖ ^ 2 := by
    calc
      _ ≤ ∫ t in a..b, (M + 2 * (ν * R ^ 2)) ^ 2 * ‖φ t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on hab ((hg.norm.pow 2).intervalIntegrable_of_Icc hab)
          (((hφ.norm.pow 2).const_mul _).intervalIntegrable_of_Icc hab)
        intro t ht
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hgBound t ht) 2
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hφSource : κ⁻¹ * (∫ t in a..b, ‖g t‖ ^ 2) ≤
      κ⁻¹ * (M + 2 * (ν * R ^ 2)) ^ 2 * ∫ t in a..b, ‖φ t‖ ^ 2 := by
    calc
      _ ≤ κ⁻¹ * ((M + 2 * (ν * R ^ 2)) ^ 2 * ∫ t in a..b, ‖φ t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hgIntegral (inv_nonneg.mpr hκ.le)
      _ = _ := by ring
  have hchoice := hu.periodicCoreLinearResidual_endpoint_or_fullSource (origin := origin)
    hν hmean hscale hr hrs hs hδ hR O hO hhi P P' φ z j hz hterminal hforcing.1 hforcing.2 hcharge
  exact ⟨z, hterminal, hz, hgBound, henergy.1, henergy.2,
    (fun t ht => (henergy.1 t ht).trans hφSource), henergy.2.trans hφSource, hchoice.1, hchoice.2⟩

end NavierStokes
