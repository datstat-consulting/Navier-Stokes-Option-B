import PeriodicUnrestrictedParabolicRegistry

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- A preassigned list covers the charged continuous physical tests on all
    parabolic subwindows of the selected regular prefix. -/
def UnrestrictedPhysicalSourceCoverage {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (horizon charge K S : ℝ) (J : Finset OwnershipSpatialSourceIndex) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ horizon →
  ∀ scale : ℝ, 0 < scale → scale ^ 2 * (b - a) ≤ S →
  ∀ G : ℝ → PhysicalPeriodicSource,
    ContinuousOn G (Icc a b) → (∀ t ∈ Icc a b, ‖G t‖ ≤ scale * K) →
    charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ P, j.2 ∈ J) ∧ (charge / (4 * (K * Real.sqrt S))) ^ 2 ≤ affineBundleChargeSq hu a b P

theorem SolvesOn.exists_unrestrictedPhysicalSourceCoverage
    {T ν horizon charge K S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hK : 0 < K) (hS : 0 < S) :
    ∃ J : Finset OwnershipSpatialSourceIndex, UnrestrictedPhysicalSourceCoverage hu horizon charge K S J :=
  hu.exists_unrestrictedPhysicalSource_parabolic_registry hhorizon hcharge hK hS

end NavierStokes
