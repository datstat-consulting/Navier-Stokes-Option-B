import PeriodicCoreResidual

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The moving-filter and viscosity-commutator entries of the grouped core
    equation, in equation order. -/
def periodicCoreLinearResidualIndex (j : Fin 2) : Fin 8 := ![0, 1] j

/-- The linear residual acts on the unfiltered energy section. -/
noncomputable def periodicCoreLinearResidualOperator (O : Finset WaveVector) (ν scale : ℝ)
    (P P' : ModeState O →L[ℝ] ModeState O) (j : Fin 2) :
    PeriodicCoreEnergySpace O →L[ℝ] PeriodicCoreEnergySpace O :=
  let A := periodicCoreEnergyViscosity O ν scale
  let V := periodicCoreEnergyMap O P
  ![periodicCoreEnergyMap O P', A.comp V - V.comp A] j

theorem periodicCoreEnergyViscosity_section_transport (O : Finset WaveVector) (ν scale : ℝ) (x : ModeState O) :
    periodicCoreEnergyViscosity O ν scale (periodicCoreEnergyTransport O scale x) =
      periodicCoreEnergyTransport O scale (scale⁻¹ ^ 2 • sectionViscousModes ν x) := by
  simp only [periodicCoreEnergyTransport, ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe,
    map_smul, periodicCoreEnergyViscosity_eq_modes]
  exact smul_comm _ _ _

/-- Both linear entries are exact operator identities, including the order
    of the viscosity commutator. -/
theorem periodicCoreLinearResidualOperator_apply (O : Finset WaveVector) (ν scale : ℝ)
    (P P' : ModeState O →L[ℝ] ModeState O) (c : WaveVector → ComplexVelocity) (j : Fin 2) :
    periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c
      (periodicCoreLinearResidualIndex j)) =
      periodicCoreLinearResidualOperator O ν scale P P' j
        (periodicCoreEnergyTransport O scale (fun k => c k)) := by
  let E := periodicCoreEnergyTransport O scale
  let x : ModeState O := fun k => c k
  let A := periodicCoreEnergyViscosity O ν scale
  let V := periodicCoreEnergyMap O P
  fin_cases j
  · change E (P' x) = periodicCoreEnergyMap O P' (E x)
    exact (periodicCoreEnergyMap_transport O scale P' x).symm
  · change E (scale⁻¹ ^ 2 • (sectionViscousModes ν (P x) - P (sectionViscousModes ν x))) =
      A (V (E x)) - V (A (E x))
    have hmode : (scale⁻¹ ^ 2 : ℝ) • (sectionViscousModes ν (P x) - P (sectionViscousModes ν x)) =
        scale⁻¹ ^ 2 • sectionViscousModes ν (P x) - P (scale⁻¹ ^ 2 • sectionViscousModes ν x) := by
      exact (smul_sub (scale⁻¹ ^ 2 : ℝ) (sectionViscousModes ν (P x)) (P (sectionViscousModes ν x))).trans
        (congrArg (fun v => scale⁻¹ ^ 2 • sectionViscousModes ν (P x) - v)
          (P.map_smul (scale⁻¹ ^ 2 : ℝ) (sectionViscousModes ν x)).symm)
    rw [hmode, map_sub]
    congr 1
    · exact ((periodicCoreEnergyViscosity_section_transport O ν scale (P x)).symm.trans
        (congrArg A (periodicCoreEnergyMap_transport O scale P x).symm))
    · exact ((periodicCoreEnergyMap_transport O scale P (scale⁻¹ ^ 2 • sectionViscousModes ν x)).symm.trans
        (congrArg V (periodicCoreEnergyViscosity_section_transport O ν scale x).symm))

/-- The operator norm bound is uniform in the number of section modes. -/
theorem norm_periodicCoreLinearResidualOperator_le {ν scale R M : ℝ}
    (hν : 0 ≤ ν) (hscale : 0 < scale) (hM : 0 ≤ M)
    (O : Finset WaveVector) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ModeState O →L[ℝ] ModeState O) (hP : ‖periodicCoreEnergyMap O P‖ ≤ 1)
    (hP' : ‖periodicCoreEnergyMap O P'‖ ≤ M) (j : Fin 2) :
    ‖periodicCoreLinearResidualOperator O ν scale P P' j‖ ≤ M + 2 * (ν * R ^ 2) := by
  let A := periodicCoreEnergyViscosity O ν scale
  let V := periodicCoreEnergyMap O P
  have hA : ‖A‖ ≤ ν * R ^ 2 := norm_periodicCoreEnergyViscosity_le hν hscale O hhi
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hV (x : PeriodicCoreEnergySpace O) : ‖V x‖ ≤ ‖x‖ :=
    (V.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have hAx (x : PeriodicCoreEnergySpace O) : ‖A x‖ ≤ (ν * R ^ 2) * ‖x‖ :=
    (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  fin_cases j
  · change ‖periodicCoreEnergyMap O P' x‖ ≤ _
    exact ((periodicCoreEnergyMap O P').le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hP'.trans (le_add_of_nonneg_right (by positivity))) (norm_nonneg _))
  · change ‖A (V x) - V (A x)‖ ≤ _
    calc
      _ ≤ ‖A (V x)‖ + ‖V (A x)‖ := norm_sub_le _ _
      _ ≤ (ν * R ^ 2) * ‖x‖ + (ν * R ^ 2) * ‖x‖ := add_le_add
        ((hAx _).trans (mul_le_mul_of_nonneg_left (hV _) (by positivity))) ((hV _).trans (hAx _))
      _ = (2 * (ν * R ^ 2)) * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (norm_nonneg _)

end NavierStokes
