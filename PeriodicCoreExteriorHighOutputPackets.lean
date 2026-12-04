import PeriodicHighOutputContinuousCoverage
import PeriodicPhysicalOutputSupport
import PeriodicCoreExteriorPacketBudget

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The first exterior residual charges packets in the list chosen before
    the test, provided the registry budget dominates the detector budget. -/
theorem SolvesOn.periodicCoreExteriorSix_emits_highOutput_packets
    {T ν scale origin r s horizon charge R S bound floor ρ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hshorizon : s ≤ horizon)
    (hfloor : 0 < floor) (hgap : 8 * floor ≤ ρ * scale)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hbound : 0 ≤ bound) (hbudgetBound : 360 * R * S ≤ bound ^ 2)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O)
    (J : Finset OwnershipSpatialSourceIndex) (hcoverage : HighOutputPhysicalL2SourceCoverage hu horizon charge bound J) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    ContinuousOn P I → ContinuousOn z I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1) →
    (∫ t in a..b, ‖z t‖ ^ 2) ≤ S →
    charge ≤ |∫ τ in a..b,
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 6), z τ⟫_ℝ| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketAboveFloor floor j.2.1 ∨
        ownershipInputPacketAboveFloor floor j.2.2)) ∧ (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu r s packets := by
  intro a b I c hP hz hboundP hbudget hcharge
  let D : Set PeriodicSourceIndex := {j | j.1.1 ∉ O}
  let y (t : ℝ) := (periodicCoreEnergyMap O (P t)).adjoint (z t)
  let G := periodicCoreRestrictedPhysicalSourceTest O hO D scale origin y
  have htest := periodicCoreRestrictedPhysicalSourceTest_of_detector_budget (origin := origin)
    hscale hrs.le hR hS O hO D hhi P z hP hz hboundP hbudget
  have hphys := hu.integral_periodicCoreExteriorSixPhysicalSource_eq_residual (origin := origin)
    hν hmean hscale hr hrs.le hs O hO P P' z
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs.le
  change (∫ t in Ioc r s, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    ∫ t in Ioc a b,
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P t) (P' t) (c t) 6), z t⟫_ℝ at hphys
  rw [← intervalIntegral.integral_of_le hab] at hphys
  have hwork : charge ≤ |∫ t in Ioc r s,
      (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| := by
    rw [hphys]
    exact hcharge
  exact hu.highOutputPhysicalL2SourceCoverage_of_continuous J hcoverage hr hrs hshorizon hbound
    hfloor hgap O hlo G htest.1 (htest.2.trans hbudgetBound)
    (fun t _ i hi => periodicCoreRestrictedPhysicalSourceTest_repr_eq_zero_of_output_notMem O hO D scale origin y t i hi) hwork

/-- The second exterior residual charges packets in the list chosen before
    the test, provided the registry budget dominates the detector budget. -/
theorem SolvesOn.periodicCoreExteriorSeven_emits_highOutput_packets
    {T ν scale origin r s horizon charge R S bound floor ρ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hshorizon : s ≤ horizon)
    (hfloor : 0 < floor) (hgap : 8 * floor ≤ ρ * scale)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hbound : 0 ≤ bound) (hbudgetBound : 360 * R * S ≤ bound ^ 2)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O)
    (J : Finset OwnershipSpatialSourceIndex) (hcoverage : HighOutputPhysicalL2SourceCoverage hu horizon charge bound J) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    ContinuousOn P I → ContinuousOn z I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1) →
    (∫ t in a..b, ‖z t‖ ^ 2) ≤ S →
    charge ≤ |∫ τ in a..b,
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 7), z τ⟫_ℝ| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketAboveFloor floor j.2.1 ∨
        ownershipInputPacketAboveFloor floor j.2.2)) ∧ (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu r s packets := by
  intro a b I c hP hz hboundP hbudget hcharge
  let D : Set PeriodicSourceIndex := {j | j.1.1 ∈ O ∧ j.2.1 ∉ O}
  let y (t : ℝ) := (periodicCoreEnergyMap O (P t)).adjoint (z t)
  let G := periodicCoreRestrictedPhysicalSourceTest O hO D scale origin y
  have htest := periodicCoreRestrictedPhysicalSourceTest_of_detector_budget (origin := origin)
    hscale hrs.le hR hS O hO D hhi P z hP hz hboundP hbudget
  have hphys := hu.integral_periodicCoreExteriorSevenPhysicalSource_eq_residual (origin := origin)
    hν hmean hscale hr hrs.le hs O hO P P' z
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs.le
  change (∫ t in Ioc r s, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    ∫ t in Ioc a b,
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P t) (P' t) (c t) 7), z t⟫_ℝ at hphys
  rw [← intervalIntegral.integral_of_le hab] at hphys
  have hwork : charge ≤ |∫ t in Ioc r s,
      (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| := by
    rw [hphys]
    exact hcharge
  exact hu.highOutputPhysicalL2SourceCoverage_of_continuous J hcoverage hr hrs hshorizon hbound
    hfloor hgap O hlo G htest.1 (htest.2.trans hbudgetBound)
    (fun t _ i hi => periodicCoreRestrictedPhysicalSourceTest_repr_eq_zero_of_output_notMem O hO D scale origin y t i hi) hwork

end NavierStokes
