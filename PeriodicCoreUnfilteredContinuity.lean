import PeriodicCoreUnfilteredEquation

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The full, unfiltered convection forcing is continuous on a regular
    normalized prefix, including its exterior Fourier inputs. -/
theorem SolvesOn.continuousOn_periodicCoreUnfilteredForcing
    {T ν scale origin r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (O : Finset WaveVector) :
    let I := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    ContinuousOn (fun t => periodicCoreEnergyTransport O scale
      (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c t) (c t)))) I := by
  intro I c
  have hclock : MapsTo (physicalTime scale origin) I (Icc 0 s) := by
    intro t ht
    exact ⟨hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
      (physicalTime_monotone scale origin ht.1)),
      (physicalTime_monotone scale origin ht.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hclockc : ContinuousOn (physicalTime scale origin) I := by unfold physicalTime; fun_prop
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) I :=
    (hu.continuousOn_velocityFourierCoeff hs k).comp hclockc hclock
  have hdec : UniformFourierDecayOn I c := by
    obtain h := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
    intro n
    obtain ⟨M, hM, hbound⟩ := h n
    exact ⟨M, hM, fun t ht => hbound (physicalTime scale origin t) (hclock ht)⟩
  have hB : ContinuousOn (fun t => sectionProjectedConvection O (c t) (c t)) I := by
    apply continuousOn_pi.mpr
    intro k
    exact (smooth_lerayMode k.1).continuous.comp_continuousOn
      (continuousOn_fullConvection hdec hdec hc hc k.1)
  exact (periodicCoreEnergyTransport O scale).continuous.comp_continuousOn
    ((hB.const_smul (scale⁻¹ ^ 2 : ℝ)).neg)

end NavierStokes
