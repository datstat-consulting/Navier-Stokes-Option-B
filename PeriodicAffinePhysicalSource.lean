import PeriodicAffineResidualTime
import PeriodicAffineBilinearTransposition

open MeasureTheory Set

namespace NavierStokes

/-- The affine chart's finite two-frequency test, expressed at physical
    time. The chart and test are fixed before the source is paired. -/
noncomputable def affineResidualPhysicalTest (scale : ℝˣ) (origin M : ℝ) (S : Finset WaveVector)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : Space → Space) (t : ℝ) : PhysicalPeriodicSource :=
  finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
    (affineResidualSourceKernel scale (e (normalizedTime scale origin t)) (center (normalizedTime scale origin t)) Ψ)

/-- The moving two-input source remains continuous after converting the
    chart clock back to physical time. -/
theorem continuousOn_affineResidualPhysicalTest {I J : Set ℝ}
    (scale : ℝˣ) (origin M : ℝ) (S : Finset WaveVector)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    (hclock : MapsTo (normalizedTime scale origin) J I)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    ContinuousOn (affineResidualPhysicalTest scale origin M S center e Ψ) J := by
  have hkernel : ContinuousOn (fun t => finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
      (affineResidualSourceKernel scale (e t) (center t) Ψ)) I :=
    continuousOn_finitePeriodicSourceTest_one _ _ fun z _ =>
      continuousOn_affineResidualSourceKernel scale center e hc he hΨ hΨc z
  have htime : Continuous (normalizedTime scale origin) := by unfold normalizedTime; fun_prop
  exact hkernel.comp htime.continuousOn hclock

/-- The chart test is an actual square-integrable physical source on
    every finite ownership interval on which the chart is regular. -/
theorem affineResidualPhysicalTest_memLp {I : Set ℝ} {a b origin M : ℝ}
    (scale : ℝˣ) (S : Finset WaveVector) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    (hclock : MapsTo (normalizedTime scale origin) (Icc a b) I)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    MemLp (affineResidualPhysicalTest scale origin M S center e Ψ) 2 (ownershipTimeMeasure a b) := by
  let g := affineResidualPhysicalTest scale origin M S center e Ψ
  let μ := ownershipTimeMeasure a b
  have hcont : ContinuousOn g (Icc a b) :=
    continuousOn_affineResidualPhysicalTest scale origin M S center e hc he hclock hΨ hΨc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ C := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with t ht
    exact hC t (Ioc_subset_Icc_self ht)
  exact MemLp.of_bound ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C hbound

end NavierStokes
