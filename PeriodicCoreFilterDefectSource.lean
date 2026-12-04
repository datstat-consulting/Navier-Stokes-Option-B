import PeriodicCorePhysicalSource
import PeriodicCoreResidual

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The internal filter-defect residual is the negative core quadratic
    term tested against the adjoint defect of the filter. -/
theorem real_inner_periodicCoreFilterDefect_eq_quadratic
    (ν scale : ℝ) (O : Finset WaveVector) (P P' : ModeState O →L[ℝ] ModeState O)
    (c : WaveVector → ComplexVelocity) (z : PeriodicCoreEnergySpace O) :
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 2), z⟫_ℝ =
      -⟪periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale P c),
        z - (periodicCoreEnergyMap O P).adjoint z⟫_ℝ := by
  have hres : periodicCoreResidualModes ν scale P P' c 2 =
      -periodicCoreQuadraticModes scale P c + P (periodicCoreQuadraticModes scale P c) := by
    simp [periodicCoreResidualModes, periodicCoreQuadraticModes]
    module
  have heq : periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 2) =
      -periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale P c) +
        periodicCoreEnergyMap O P (periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale P c)) := by
    rw [hres, map_add, map_neg, periodicCoreEnergyMap_transport]
  rw [heq, inner_add_left, inner_neg_left, inner_sub_right,
    ← ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Exact physical source transposition for the core filter-defect term.
    The same filter remains on both velocity inputs. -/
theorem SolvesOn.real_inner_periodicCoreFilterDefect_eq_physicalSource
    {T ν scale origin τ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (P' : ModeState O →L[ℝ] ModeState O) (z : PeriodicCoreEnergySpace O) :
    let P := periodicCoreModeFilter O
      (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
    let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let z' := z - (periodicCoreEnergyMap O P).adjoint z
    let G := periodicCoreConvectionSourceTest 1 O (periodicCoreComplexFilter O p₀ p₂ Q C)
      (periodicCoreSourceProfile O scale z')
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 2), z⟫_ℝ =
      -(⟪G, normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin τ)⟫_ℂ).re := by
  intro P c z' G
  rw [real_inner_periodicCoreFilterDefect_eq_quadratic]
  exact congrArg Neg.neg (hu.real_inner_periodicCoreQuadraticModes_eq_physicalSource hscale ht O hO p₀ p₂ Q C z')

end NavierStokes
