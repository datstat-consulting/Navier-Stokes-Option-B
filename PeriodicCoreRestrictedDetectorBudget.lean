import PeriodicCoreRestrictedPhysicalEnergy
import PeriodicCoreMixedContractions

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- A contractive core filter transfers a detector's fixed L² budget to the
    physical source test for any ordered input restriction. -/
theorem periodicCoreRestrictedPhysicalSourceTest_of_detector_budget
    {scale origin r s R S : ℝ} (hscale : 0 < scale) (hrs : r ≤ s) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (O : Finset WaveVector) (hO : 0 ∉ O) (D : Set PeriodicSourceIndex)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let y (t : ℝ) := (periodicCoreEnergyMap O (P t)).adjoint (z t)
    ContinuousOn P I → ContinuousOn z I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1) →
    (∫ t in a..b, ‖z t‖ ^ 2) ≤ S →
    ContinuousOn (periodicCoreRestrictedPhysicalSourceTest O hO D scale origin y) (Icc r s) ∧
    (∫ t in Ioc r s, ‖periodicCoreRestrictedPhysicalSourceTest O hO D scale origin y t‖ ^ 2) ≤
      (360 * R) * S := by
  intro a b I y hP hz hbound hbudget
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hy : ContinuousOn y I := continuousOn_periodicCoreAdjointDetector O hP hz
  have hclock : MapsTo (normalizedTime scale origin) (Icc r s) I := by
    intro t ht
    exact ⟨normalizedTime_monotone scale origin ht.1, normalizedTime_monotone scale origin ht.2⟩
  have hcont := continuousOn_periodicCoreRestrictedPhysicalSourceTest O hO D scale origin y hclock hy
  have hyz : (∫ t in a..b, ‖y t‖ ^ 2) ≤ ∫ t in a..b, ‖z t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on hab ((hy.norm.pow 2).intervalIntegrable_of_Icc hab)
      ((hz.norm.pow 2).intervalIntegrable_of_Icc hab)
    intro t ht
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_periodicCoreAdjointDetector_le O (P t) (z t) (hbound t ht)) 2
  refine ⟨hcont, ?_⟩
  exact (periodicCoreRestrictedPhysicalSourceTest_energy_le (origin := origin)
    hscale hrs hR O hO D hhi y hy).trans
      (mul_le_mul_of_nonneg_left (hyz.trans hbudget) (by positivity))

end NavierStokes
