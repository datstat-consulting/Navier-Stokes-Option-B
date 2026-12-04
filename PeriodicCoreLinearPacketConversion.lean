import PeriodicCoreLinearAdjointConversion
import PeriodicCoreLinearSourceEnergy
import PeriodicCoreFullSourcePackets

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 6000000 in
/-- A charged linear core residual yields a reset endpoint or a charged
    ownership packet bundle for the full physical Fourier source. -/
theorem SolvesOn.exists_periodicCoreLinearResidual_endpoint_or_packets
    {T ν scale origin r s δ ρ R M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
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
    let C := M + 2 * (ν * R ^ 2)
    let bound := Real.sqrt (360 * R) * κ⁻¹ * C * Real.sqrt (∫ t in a..b, ‖φ t‖ ^ 2)
    ContinuousOn P I → ContinuousOn P' I → ContinuousOn φ I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    δ ≤ |∫ t in a..b, ⟪Rj t, φ t⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O,
      z b = 0 ∧ (∀ t ∈ I, HasDerivWithinAt z (A.adjoint (z t) - g t) I t) ∧
      (∀ t ∈ I, ‖z t‖ ^ 2 ≤ κ⁻¹ * C ^ 2 * ∫ q in a..b, ‖φ q‖ ^ 2) ∧
      (δ / 2 ≤ |⟪x a, z a⟫_ℝ| ∨
        ∃ packets : Finset OwnershipInteractionPacketIndex,
          (δ / 2) ^ 2 / 2 ≤ bound ^ 2 * affineBundleChargeSq hu r s packets) := by
  intro a b I c E A x B g Rj κ C bound hP hP' hφ hbound hcharge
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs.le
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hφnonneg : 0 ≤ ∫ t in a..b, ‖φ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg ‖φ t‖)
  have hboundnonneg : 0 ≤ bound := by dsimp only [bound]; positivity
  obtain ⟨z, hterminal, hz, _hgBound, _hzbound, _hzint, hzφ, _hzφint, hchoice, _hG⟩ :=
    hu.exists_periodicCoreLinearResidual_adjoint_conversion (origin := origin)
      hν hmean hscale hr hrs.le hs hδ hρ hR hM O hO hlo hhi P P' φ j hP hP' hφ hbound hcharge
  refine ⟨z, hterminal, hz, hzφ, ?_⟩
  rcases hchoice with hreset | hsource
  · exact Or.inl hreset
  · right
    have hclock : MapsTo (normalizedTime scale origin) (Icc r s) I := by
      intro t ht
      exact ⟨normalizedTime_monotone scale origin ht.1, normalizedTime_monotone scale origin ht.2⟩
    have hzc : ContinuousOn z I := fun t ht => (hz t ht).continuousWithinAt
    have hcont := continuousOn_periodicCoreFullPhysicalSourceTest O hO scale origin z hclock hzc
    have henergy := (periodicCoreLinearAdjoint_source_energy_le (origin := origin)
      hν hscale hrs.le hρ hR hM O hO hlo hhi P P' φ z j hP hP' hφ hbound hz hterminal).2
    have hboundSq : bound ^ 2 = (360 * R) * κ⁻¹ ^ 2 * C ^ 2 * ∫ t in a..b, ‖φ t‖ ^ 2 := by
      dsimp only [bound]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hφnonneg]
    have hphysicalBound : (∫ t in Ioc r s, ‖periodicCoreFullPhysicalSourceTest O hO scale origin z t‖ ^ 2) ≤ bound ^ 2 :=
      henergy.trans_eq hboundSq.symm
    have hnorm : (∫ t in a..b,
        (⟪periodicFullConvectionSourceTest hscale O hO (periodicCoreSourceProfile O scale (z t)),
          normalizedFourierSourceAt hu hscale origin t⟫_ℂ).re) =
        ∫ t in a..b, ⟪E (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c t) (c t))), z t⟫_ℝ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (hu.real_inner_periodicCoreUnfilteredForcing_eq_source hν hmean hscale
        (physicalTime_mem_Ico hscale.ne' hr hs ht) O hO (z t)).symm
    have hphys := hu.integral_periodicCoreFullPhysicalSource_eq_unfiltered (origin := origin)
      hν hmean hscale hr hrs.le hs O hO z
    change (∫ t in Ioc r s,
      (⟪periodicCoreFullPhysicalSourceTest O hO scale origin z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
      ∫ t in Ioc a b, ⟪E (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c t) (c t))), z t⟫_ℝ at hphys
    rw [← intervalIntegral.integral_of_le hab] at hphys
    have hwork : δ / 2 ≤ |∫ t in Ioc r s,
        (⟪periodicCoreFullPhysicalSourceTest O hO scale origin z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| := by
      rw [hnorm] at hsource
      rw [hphys]
      exact hsource
    exact hu.periodicCoreFullPhysicalSource_emits_packets hr hrs hs (half_pos hδ) hboundnonneg O hO z
      hcont hphysicalBound hwork

end NavierStokes
