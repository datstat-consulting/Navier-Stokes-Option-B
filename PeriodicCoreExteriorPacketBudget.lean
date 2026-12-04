import PeriodicCoreExteriorPackets
import PeriodicCoreRestrictedDetectorBudget

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- A charged first exterior residual yields packets with a constant fixed
    by the output band and the detector budget. -/
theorem SolvesOn.periodicCoreExteriorSix_emits_packets_of_detector_budget
    {T ν scale origin r s charge R S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hcharge : 0 < charge) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) :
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
      charge ^ 2 / 2 ≤ (360 * R * S) * affineBundleChargeSq hu r s packets := by
  intro a b I c hP hz hbound hbudget hcharge'
  let D : Set PeriodicSourceIndex := {j | j.1.1 ∉ O}
  have htest := periodicCoreRestrictedPhysicalSourceTest_of_detector_budget (origin := origin)
    hscale hrs.le hR hS O hO D hhi P z hP hz hbound hbudget
  let M := Real.sqrt (360 * R * S)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = 360 * R * S := Real.sq_sqrt (by positivity)
  have henergy := htest.2.trans_eq hMsq.symm
  obtain ⟨packets, hp⟩ := hu.periodicCoreExteriorSix_emits_packets (origin := origin)
    hν hmean hscale hr hrs hs hcharge hM O hO P P' z htest.1 henergy hcharge'
  exact ⟨packets, hMsq ▸ hp⟩

/-- A charged second exterior residual yields packets with a constant fixed
    by the output band and the detector budget. -/
theorem SolvesOn.periodicCoreExteriorSeven_emits_packets_of_detector_budget
    {T ν scale origin r s charge R S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hcharge : 0 < charge) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) :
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
      charge ^ 2 / 2 ≤ (360 * R * S) * affineBundleChargeSq hu r s packets := by
  intro a b I c hP hz hbound hbudget hcharge'
  let D : Set PeriodicSourceIndex := {j | j.1.1 ∈ O ∧ j.2.1 ∉ O}
  have htest := periodicCoreRestrictedPhysicalSourceTest_of_detector_budget (origin := origin)
    hscale hrs.le hR hS O hO D hhi P z hP hz hbound hbudget
  let M := Real.sqrt (360 * R * S)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = 360 * R * S := Real.sq_sqrt (by positivity)
  have henergy := htest.2.trans_eq hMsq.symm
  obtain ⟨packets, hp⟩ := hu.periodicCoreExteriorSeven_emits_packets (origin := origin)
    hν hmean hscale hr hrs hs hcharge hM O hO P P' z htest.1 henergy hcharge'
  exact ⟨packets, hMsq ▸ hp⟩

end NavierStokes
