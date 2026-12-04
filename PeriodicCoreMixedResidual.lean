import PeriodicCoreResidual

open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- Move the core output filter to the detector for the first ordered
    in-band complement interaction. -/
theorem real_inner_periodicCoreResidual_three_eq_mixed
    (ν scale : ℝ) (O : Finset WaveVector) (P P' : ModeState O →L[ℝ] ModeState O)
    (c : WaveVector → ComplexVelocity) (z : PeriodicCoreEnergySpace O) :
    let w := modeValue O (fun k => c k)
    let v := modeValue O (P (fun k => c k))
    let d := w - v
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 3), z⟫_ℝ =
      ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O d v)),
        (periodicCoreEnergyMap O P).adjoint z⟫_ℝ := by
  intro w v d
  have hres : periodicCoreResidualModes ν scale P P' c 3 =
      P (-(scale⁻¹ ^ 2 • sectionProjectedConvection O d v)) := by
    change -(scale⁻¹ ^ 2 • P (sectionProjectedConvection O d v)) = _
    simp only [map_neg, map_smul]
  rw [hres, ← periodicCoreEnergyMap_transport, ← ContinuousLinearMap.adjoint_inner_right]

/-- The second ordered interaction retains its input order. -/
theorem real_inner_periodicCoreResidual_four_eq_mixed
    (ν scale : ℝ) (O : Finset WaveVector) (P P' : ModeState O →L[ℝ] ModeState O)
    (c : WaveVector → ComplexVelocity) (z : PeriodicCoreEnergySpace O) :
    let w := modeValue O (fun k => c k)
    let v := modeValue O (P (fun k => c k))
    let d := w - v
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 4), z⟫_ℝ =
      ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O v d)),
        (periodicCoreEnergyMap O P).adjoint z⟫_ℝ := by
  intro w v d
  have hres : periodicCoreResidualModes ν scale P P' c 4 =
      P (-(scale⁻¹ ^ 2 • sectionProjectedConvection O v d)) := by
    change -(scale⁻¹ ^ 2 • P (sectionProjectedConvection O v d)) = _
    simp only [map_neg, map_smul]
  rw [hres, ← periodicCoreEnergyMap_transport, ← ContinuousLinearMap.adjoint_inner_right]

/-- The complement-complement interaction has the same output adjoint. -/
theorem real_inner_periodicCoreResidual_five_eq_mixed
    (ν scale : ℝ) (O : Finset WaveVector) (P P' : ModeState O →L[ℝ] ModeState O)
    (c : WaveVector → ComplexVelocity) (z : PeriodicCoreEnergySpace O) :
    let w := modeValue O (fun k => c k)
    let v := modeValue O (P (fun k => c k))
    let d := w - v
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 5), z⟫_ℝ =
      ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O d d)),
        (periodicCoreEnergyMap O P).adjoint z⟫_ℝ := by
  intro w v d
  have hres : periodicCoreResidualModes ν scale P P' c 5 =
      P (-(scale⁻¹ ^ 2 • sectionProjectedConvection O d d)) := by
    change -(scale⁻¹ ^ 2 • P (sectionProjectedConvection O d d)) = _
    simp only [map_neg, map_smul]
  rw [hres, ← periodicCoreEnergyMap_transport, ← ContinuousLinearMap.adjoint_inner_right]

end NavierStokes
