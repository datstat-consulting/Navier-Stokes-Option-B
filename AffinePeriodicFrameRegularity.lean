import AffineFrameFrontier
import AffinePressureExterior
import PeriodicAffineChartContinuation

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 5000000 in
/-- A periodic low-frequency affine chart supplies the continuous frame,
    inverse frame, and frame derivative used by the annular generator. -/
theorem SolvesOn.periodicLowFrequencyChart_frame_regularity
    {T ν origin M r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s)
    (scale : ℝˣ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc r s)) :
    let F' (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap
    (∀ t ∈ Icc r s, HasDerivWithinAt (fun q => (F q).toContinuousLinearMap) (F' t) (Icc r s) t) ∧
    ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc r s) ∧
    ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc r s) ∧
    ContinuousOn F' (Icc r s) ∧
    ContinuousOn (fun t => (euclideanPressureFrame (F t)).symm.toContinuousLinearMap) (Icc r s) := by
  intro F'
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hchart t ht).1.continuousWithinAt
  have hFderiv (t : ℝ) (ht : t ∈ Icc r s) :
      HasDerivWithinAt (fun q => (F q).toContinuousLinearMap) (F' t) (Icc r s) t :=
    (hchart t ht).2
  have hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc r s) :=
    fun t ht => (hFderiv t ht).continuousWithinAt
  have hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc r s) :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hFderiv t ht)).continuousWithinAt
  have hstrain := hu.continuousOn_periodicLowFrequencyStrain hν hM hrs scale center hclock hc
  have hF' : ContinuousOn F' (Icc r s) := (hstrain.clm_comp hF).const_smul ((scale : ℝ)⁻¹ ^ 2)
  let chart := EuclideanSpace.equiv (Fin 3) ℝ
  have hEuclid : ContinuousOn (fun t => chart.symm.toContinuousLinearMap.comp
      (((F t).symm.toContinuousLinearMap).comp chart.toContinuousLinearMap)) (Icc r s) :=
    continuousOn_const.clm_comp (hFinv.clm_comp continuousOn_const)
  have hAinv : ContinuousOn (fun t => (euclideanPressureFrame (F t)).symm.toContinuousLinearMap) (Icc r s) := by
    change ContinuousOn (fun t => chart.symm.toContinuousLinearMap.comp
      (((F t).symm.toContinuousLinearMap).comp chart.toContinuousLinearMap)) (Icc r s)
    exact hEuclid
  exact ⟨hFderiv, hF, hFinv, hF', hAinv⟩

end NavierStokes
