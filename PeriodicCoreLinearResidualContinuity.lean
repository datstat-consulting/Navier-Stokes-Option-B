import PeriodicCoreLinearResidualOperator
import PeriodicCoreUnfilteredContinuity

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The moving-filter and commutator operators vary continuously with the
    two core-filter operator families. -/
theorem continuousOn_periodicCoreLinearResidualOperator {I : Set ℝ}
    (O : Finset WaveVector) (ν scale : ℝ) {P P' : ℝ → ModeState O →L[ℝ] ModeState O}
    (hP : ContinuousOn P I) (hP' : ContinuousOn P' I) (j : Fin 2) :
    ContinuousOn (fun t => periodicCoreLinearResidualOperator O ν scale (P t) (P' t) j) I := by
  have hV : ContinuousOn (fun t => periodicCoreEnergyMap O (P t)) I := by
    simpa only [periodicCoreEnergyMap] using (continuousOn_const.clm_comp (hP.clm_comp continuousOn_const))
  have hV' : ContinuousOn (fun t => periodicCoreEnergyMap O (P' t)) I := by
    simpa only [periodicCoreEnergyMap] using (continuousOn_const.clm_comp (hP'.clm_comp continuousOn_const))
  fin_cases j
  · exact hV'
  · exact (continuousOn_const.clm_comp hV).sub (hV.clm_comp continuousOn_const)

/-- Regularity supplies the two integral hypotheses used by linear-residual
    adjoint transposition. -/
theorem SolvesOn.periodicCoreLinearResidual_pairings_intervalIntegrable
    {T ν scale origin r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (O : Finset WaveVector)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (φ z : ℝ → PeriodicCoreEnergySpace O) (j : Fin 2) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    ContinuousOn P I → ContinuousOn P' I → ContinuousOn φ I → ContinuousOn z I →
    IntervalIntegrable (fun t => ⟪E (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c t) (c t))), z t⟫_ℝ)
      volume a b ∧
    IntervalIntegrable (fun t => ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t)
      (periodicCoreLinearResidualIndex j)), φ t⟫_ℝ) volume a b := by
  intro a b I c E hP hP' hφ hz
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hf := hu.continuousOn_periodicCoreUnfilteredForcing (origin := origin) hscale hr hs O
  have hR := (hu.continuousOn_periodicCoreSources (origin := origin) hscale hr hs O P P' hP hP').2
    (periodicCoreLinearResidualIndex j)
  exact ⟨(hf.inner hz).intervalIntegrable_of_Icc hab, (hR.inner hφ).intervalIntegrable_of_Icc hab⟩

end NavierStokes
