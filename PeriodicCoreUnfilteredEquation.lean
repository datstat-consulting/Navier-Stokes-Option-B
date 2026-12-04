import PeriodicCoreAdjoint

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The unfiltered finite energy section obeys the exact periodic equation;
    its forcing retains both in-band and exterior Fourier inputs. -/
theorem SolvesOn.hasDerivWithinAt_periodicCoreUnfilteredEnergy
    {T ν scale origin r s τ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hs : s < T)
    (hτ : τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) (O : Finset WaveVector) :
    let I := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let x (t : ℝ) : ModeState O := fun k => c t k
    let E := periodicCoreEnergyTransport O scale
    let A := periodicCoreEnergyViscosity O ν scale
    HasDerivWithinAt (fun t => E (x t))
      (-(A (E (x τ))) + E (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c τ) (c τ)))) I τ := by
  intro I c x E A
  have htime : MapsTo (physicalTime scale origin) I (Icc 0 s) := by
    intro t ht
    exact ⟨hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
      (physicalTime_monotone scale origin ht.1)),
      (physicalTime_monotone scale origin ht.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hx : HasDerivWithinAt x
      (scale⁻¹ ^ 2 • (-(sectionProjectedConvection O (c τ) (c τ)) - sectionViscousModes ν (x τ))) I τ := by
    apply hasDerivWithinAt_pi.mpr
    intro k
    have h := hu.hasDerivWithinAt_velocityFourierCoeff_Icc hν hs (htime hτ) k
    exact h.scomp τ (physicalTime_hasDerivAt scale origin τ).hasDerivWithinAt htime
  have hx' : HasDerivWithinAt x
      (-(scale⁻¹ ^ 2 • sectionViscousModes ν (x τ)) +
        (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c τ) (c τ)))) I τ := by
    refine hx.congr_deriv ?_
    module
  exact hasDerivWithinAt_periodicCoreEnergy hx'

end NavierStokes
