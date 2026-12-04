import PeriodicCoreMixedResidual

open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The first exterior term retains the full second input. -/
theorem real_inner_periodicCoreResidual_six_eq_exterior
    (ν scale : ℝ) (O : Finset WaveVector) (P P' : ModeState O →L[ℝ] ModeState O)
    (c : WaveVector → ComplexVelocity) (z : PeriodicCoreEnergySpace O) :
    let w := modeValue O (fun k => c k)
    let e := c - w
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 6), z⟫_ℝ =
      ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O e c)),
        (periodicCoreEnergyMap O P).adjoint z⟫_ℝ := by
  intro w e
  have hres : periodicCoreResidualModes ν scale P P' c 6 =
      P (-(scale⁻¹ ^ 2 • sectionProjectedConvection O e c)) := by
    change -(scale⁻¹ ^ 2 • P (sectionProjectedConvection O e c)) = _
    simp only [map_neg, map_smul]
  rw [hres, ← periodicCoreEnergyMap_transport, ← ContinuousLinearMap.adjoint_inner_right]

/-- The second exterior term keeps the in-band input in the first slot. -/
theorem real_inner_periodicCoreResidual_seven_eq_exterior
    (ν scale : ℝ) (O : Finset WaveVector) (P P' : ModeState O →L[ℝ] ModeState O)
    (c : WaveVector → ComplexVelocity) (z : PeriodicCoreEnergySpace O) :
    let w := modeValue O (fun k => c k)
    let e := c - w
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 7), z⟫_ℝ =
      ⟪periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O w e)),
        (periodicCoreEnergyMap O P).adjoint z⟫_ℝ := by
  intro w e
  have hres : periodicCoreResidualModes ν scale P P' c 7 =
      P (-(scale⁻¹ ^ 2 • sectionProjectedConvection O w e)) := by
    change -(scale⁻¹ ^ 2 • P (sectionProjectedConvection O w e)) = _
    simp only [map_neg, map_smul]
  rw [hres, ← periodicCoreEnergyMap_transport, ← ContinuousLinearMap.adjoint_inner_right]

end NavierStokes
