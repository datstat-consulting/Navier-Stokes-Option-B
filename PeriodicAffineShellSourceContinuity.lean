import CutoffMetricLaplacianContinuity
import PeriodicAffineFieldDirectionalContinuity
import PeriodicAffineRemainderDriftContinuity
import PeriodicAffineShellSourceSupport

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The actual cutoff-shell residual is jointly continuous and has the
    fixed compact cutoff support on a regular affine chart. -/
theorem SolvesOn.continuousOn_periodicAffine_shellSource
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    let χS (x : Space) := χ (chart.symm x)
    let shell (q : ℝ × V) := periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart q.2, q.1)
    ContinuousOn shell (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, ∀ y ∉ tsupport χ, shell (t, y) = 0 := by
  intro χS shell
  let J := Icc a b ×ˢ (univ : Set V)
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let P := affinePressure clock center B p
  let σ := (scale : ℝ)⁻¹ ^ 2
  let low (q : ℝ × V) := parabolicAffineRemainderDrift scale (F q.1)
    (periodicLowFrequencyVelocity M (fun x => u (x, clock q.1))) (center q.1) (chart q.2)
  let v (q : ℝ × V) := (1 - χS (chart q.2)) • low q
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχS' : ContDiff ℝ ∞ (fderiv ℝ χS) := hχS.fderiv_right (by simp)
  have hY : ContinuousOn (fun q : ℝ × V => chart q.2) J :=
    chart.continuous.comp_continuousOn continuous_snd.continuousOn
  have hχval : ContinuousOn (fun q : ℝ × V => χS (chart q.2)) J :=
    hχS.continuous.comp_continuousOn hY
  have hχgrad : ContinuousOn (fun q : ℝ × V => fderiv ℝ χS (chart q.2)) J :=
    hχS'.continuous.comp_continuousOn hY
  obtain ⟨_hFderiv, _hF, hFinv, _hFprime, _hAinv⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  have hInv : ContinuousOn (fun q : ℝ × V => (F q.1).symm.toContinuousLinearMap) J :=
    hFinv.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hLow : ContinuousOn low J :=
    hu.continuousOn_periodicAffine_remainderDrift hν hM hab scale F center hclock hchart
  have hv : ContinuousOn v J := (continuousOn_const.sub hχval).smul hLow
  obtain ⟨hW, hP, hDW⟩ :=
    hu.continuousOn_periodicAffine_fields_and_directionalDerivative scale F center hclock hchart
  have hLap : ContinuousOn (fun q : ℝ × V => metricCutoffLaplacian (F q.1) χS (chart q.2)) J :=
    continuousOn_metricCutoffLaplacian_chart χS hχS F hFinv
  have hdiffSum : ContinuousOn (fun q : ℝ × V => ∑ i : Fin 3,
      fderiv ℝ χS (chart q.2) ((F q.1).symm (basis i)) •
        spatialFDeriv W (chart q.2, q.1) ((F q.1).symm (basis i))) J := by
    apply continuousOn_finset_sum
    intro i _
    let direction (q : ℝ × V) := (F q.1).symm (basis i)
    have hd : ContinuousOn direction J := hInv.clm_apply continuousOn_const
    exact (hχgrad.clm_apply hd).smul (hDW direction hd)
  have hDiff : ContinuousOn (fun q : ℝ × V =>
      affineDiffusionCutoffError (F q.1) χS W (chart q.2, q.1)) J := by
    change ContinuousOn (fun q : ℝ × V => metricCutoffLaplacian (F q.1) χS (chart q.2) •
      W (chart q.2, q.1) + (2 : ℝ) • ∑ i : Fin 3,
      fderiv ℝ χS (chart q.2) ((F q.1).symm (basis i)) •
        spatialFDeriv W (chart q.2, q.1) ((F q.1).symm (basis i))) J
    exact (hLap.smul hW).add (hdiffSum.const_smul (2 : ℝ))
  have hGradVec : ContinuousOn (fun q : ℝ × V => fun i : Fin 3 =>
      fderiv ℝ χS (chart q.2) (basis i)) J := by
    apply continuousOn_pi.mpr
    intro i
    exact hχgrad.clm_apply continuousOn_const
  have hfirst : ContinuousOn (fun q : ℝ × V =>
      fderiv ℝ χS (chart q.2) (low q) • W (chart q.2, q.1)) J :=
    (hχgrad.clm_apply hLow).smul hW
  have hthird : ContinuousOn (fun q : ℝ × V => (σ * P (chart q.2, q.1)) •
      (fun i => fderiv ℝ χS (chart q.2) (basis i))) J := (hP.const_mul σ).smul hGradVec
  have hcutDeriv : ContinuousOn (fun q : ℝ × V => χS (chart q.2) •
      spatialFDeriv W (chart q.2, q.1) (v q) +
        fderiv ℝ χS (chart q.2) (v q) • W (chart q.2, q.1)) J :=
    (hχval.smul (hDW v hv)).add ((hχgrad.clm_apply hv).smul hW)
  have hresult : ContinuousOn (fun q : ℝ × V =>
      fderiv ℝ χS (chart q.2) (low q) • W (chart q.2, q.1) -
      ν • affineDiffusionCutoffError (F q.1) χS W (chart q.2, q.1) +
      (σ * P (chart q.2, q.1)) • (fun i => fderiv ℝ χS (chart q.2) (basis i)) -
      (χS (chart q.2) • spatialFDeriv W (chart q.2, q.1) (v q) +
        fderiv ℝ χS (chart q.2) (v q) • W (chart q.2, q.1))) J :=
    ((hfirst.sub (hDiff.const_smul ν)).add hthird).sub hcutDeriv
  constructor
  · apply hresult.congr
    intro q hq
    have hpos : ContDiff ℝ ∞ (fun x : Space => B q.1 x + center q.1) :=
      (B q.1).contDiff.add contDiff_const
    have hWs : ContDiff ℝ ∞ (fun x : Space => W (x, q.1)) :=
      (spatialTranspose (B q.1).toContinuousLinearMap).contDiff.comp
        ((smooth_space_slice hu.velocitySmooth (hclock hq.1)).comp hpos)
    have hcut : spatialFDeriv (fun x : Spacetime => χS x.1 • W x) (chart q.2, q.1) (v q) =
        χS (chart q.2) • spatialFDeriv W (chart q.2, q.1) (v q) +
          fderiv ℝ χS (chart q.2) (v q) • W (chart q.2, q.1) :=
      spatialFDeriv_cutoff ((hχS.differentiable (by simp)) _) ((hWs.differentiable (by simp)) _) (v q)
    change affineLowFrequencyCutoffResidual (F q.1) ν σ χS W P
      (parabolicAffineRemainderDrift scale (F q.1)
        (periodicLowFrequencyVelocity M (fun x => u (x, clock q.1))) (center q.1)) (chart q.2, q.1) = _
    unfold affineLowFrequencyCutoffResidual
    dsimp only
    rw [hcut]
  · exact hu.periodicAffine_shellSource_zero_off_cutoff scale F center hclock χ

end NavierStokes
