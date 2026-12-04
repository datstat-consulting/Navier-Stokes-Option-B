import PeriodicCoreResidual
import PeriodicCoreSource

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- Half of the complement of a contraction is itself a contraction. -/
noncomputable def periodicCoreHalfComplement (O : Finset WaveVector)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) :
    PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ (PeriodicCoreEnergySpace O) - P)

theorem norm_periodicCoreHalfComplement_le (O : Finset WaveVector)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (hP : ‖P‖ ≤ 1) :
    ‖periodicCoreHalfComplement O P‖ ≤ 1 := by
  have hid : ‖ContinuousLinearMap.id ℂ (PeriodicCoreEnergySpace O)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h := norm_sub_le (ContinuousLinearMap.id ℂ (PeriodicCoreEnergySpace O)) P
  rw [periodicCoreHalfComplement, norm_smul]
  norm_num only [norm_div, norm_one, Complex.norm_ofNat] 
  linarith

theorem continuousOn_periodicCoreHalfComplement {I : Set ℝ} (O : Finset WaveVector)
    {P : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O} (hP : ContinuousOn P I) :
    ContinuousOn (fun t => periodicCoreHalfComplement O (P t)) I := by
  exact (continuousOn_const.sub hP).const_smul _

/-- The adjoint of a contractive real core filter preserves the unit-ball
    bound on its output detector. -/
theorem norm_periodicCoreAdjointDetector_le (O : Finset WaveVector)
    (P : ModeState O →L[ℝ] ModeState O) (z : PeriodicCoreEnergySpace O)
    (hP : ‖periodicCoreEnergyMap O P‖ ≤ 1) :
    ‖(periodicCoreEnergyMap O P).adjoint z‖ ≤ ‖z‖ := by
  calc
    _ ≤ ‖(periodicCoreEnergyMap O P).adjoint‖ * ‖z‖ :=
      ((periodicCoreEnergyMap O P).adjoint).le_opNorm z
    _ = ‖periodicCoreEnergyMap O P‖ * ‖z‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hP

theorem continuousOn_periodicCoreAdjointDetector {I : Set ℝ} (O : Finset WaveVector)
    {P : ℝ → ModeState O →L[ℝ] ModeState O} {z : ℝ → PeriodicCoreEnergySpace O}
    (hP : ContinuousOn P I) (hz : ContinuousOn z I) :
    ContinuousOn (fun t => (periodicCoreEnergyMap O (P t)).adjoint (z t)) I := by
  have hmap : ContinuousOn (fun t => periodicCoreEnergyMap O (P t)) I := by
    simpa only [periodicCoreEnergyMap] using
      (continuousOn_const.clm_comp (hP.clm_comp continuousOn_const))
  exact (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hmap).clm_apply hz

end NavierStokes
