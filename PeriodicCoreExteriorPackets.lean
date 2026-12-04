import PeriodicCoreExteriorPhysicalSource
import PeriodicContinuousSourcePackets

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- A charged first exterior residual emits a finite packet bundle from the
    actual full physical source on the same time interval. -/
theorem SolvesOn.periodicCoreExteriorSix_emits_packets
    {T ν scale origin r s charge M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hcharge : 0 < charge) (hM : 0 ≤ M) (O : Finset WaveVector) (hO : 0 ∉ O)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let S : Set PeriodicSourceIndex := {j | j.1.1 ∉ O}
    let y (τ : ℝ) := (periodicCoreEnergyMap O (P τ)).adjoint (z τ)
    let G := periodicCoreRestrictedPhysicalSourceTest O hO S scale origin y
    ContinuousOn G (Icc r s) → (∫ t in Ioc r s, ‖G t‖ ^ 2) ≤ M ^ 2 →
    charge ≤ |∫ τ in a..b,
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 6), z τ⟫_ℝ| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      charge ^ 2 / 2 ≤ M ^ 2 * affineBundleChargeSq hu r s packets := by
  intro a b c S y G hcont henergy hcharge'
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs.le
  have hphys := hu.integral_periodicCoreExteriorSixPhysicalSource_eq_residual (origin := origin)
    hν hmean hscale hr hrs.le hs O hO P P' z
  change (∫ t in Ioc r s, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    ∫ τ in Ioc a b,
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 6), z τ⟫_ℝ at hphys
  rw [← intervalIntegral.integral_of_le hab] at hphys
  have hwork : charge ≤ |∫ t in Ioc r s,
      (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| := by
    rw [hphys]
    exact hcharge'
  exact hu.continuousPhysicalSource_emits_packets hr hrs hs hcharge hM G hcont henergy hwork

/-- A charged second exterior residual emits a finite packet bundle from the
    actual full physical source on the same time interval. -/
theorem SolvesOn.periodicCoreExteriorSeven_emits_packets
    {T ν scale origin r s charge M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hcharge : 0 < charge) (hM : 0 ≤ M) (O : Finset WaveVector) (hO : 0 ∉ O)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let S : Set PeriodicSourceIndex := {j | j.1.1 ∈ O ∧ j.2.1 ∉ O}
    let y (τ : ℝ) := (periodicCoreEnergyMap O (P τ)).adjoint (z τ)
    let G := periodicCoreRestrictedPhysicalSourceTest O hO S scale origin y
    ContinuousOn G (Icc r s) → (∫ t in Ioc r s, ‖G t‖ ^ 2) ≤ M ^ 2 →
    charge ≤ |∫ τ in a..b,
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 7), z τ⟫_ℝ| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      charge ^ 2 / 2 ≤ M ^ 2 * affineBundleChargeSq hu r s packets := by
  intro a b c S y G hcont henergy hcharge'
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs.le
  have hphys := hu.integral_periodicCoreExteriorSevenPhysicalSource_eq_residual (origin := origin)
    hν hmean hscale hr hrs.le hs O hO P P' z
  change (∫ t in Ioc r s, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    ∫ τ in Ioc a b,
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P τ) (P' τ) (c τ) 7), z τ⟫_ℝ at hphys
  rw [← intervalIntegral.integral_of_le hab] at hphys
  have hwork : charge ≤ |∫ t in Ioc r s,
      (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| := by
    rw [hphys]
    exact hcharge'
  exact hu.continuousPhysicalSource_emits_packets hr hrs hs hcharge hM G hcont henergy hwork

end NavierStokes
