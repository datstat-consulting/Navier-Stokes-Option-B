import PeriodicLowCutoffStoppedContinuity
import AffinePeriodicFrameRegularity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 5000000 in
/-- The actual cutoff low-frequency remainder is Schwartz-continuous along
    a periodic affine chart on a compact regular-time interval. -/
theorem SolvesOn.periodicLowFrequencyChart_cutoffTaylor_continuousOn
    {T ν origin M a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ContinuousOn (fun t => periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, physicalTime scale origin t))) (Icc a b) := by
  have hb := hclock (right_mem_Icc.mpr hab)
  have hcenter : ContinuousOn center (Icc a b) := fun t ht => (hchart t ht).1.continuousWithinAt
  obtain ⟨_, hF, hFinv, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  have hclockCont : Continuous (physicalTime scale origin) := by
    exact continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  apply continuousOn_iff_continuous_restrict.mpr
  exact hu.continuous_periodicLowCutoffTaylorCoefficients hb.2
    (fun t : Icc a b => physicalTime scale origin t) (hclockCont.comp continuous_subtype_val)
    (fun t => ⟨(hclock t.property).1, physicalTime_monotone scale origin t.property.2⟩)
    scale M (fun t : Icc a b => F t) hF.restrict hFinv.restrict
    (fun t : Icc a b => center t) hcenter.restrict χ hχ hc

end NavierStokes
