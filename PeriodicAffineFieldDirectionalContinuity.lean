import PeriodicAffineHighConvectionContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The affine velocity, pressure, and spatial derivative along any
    continuous direction are jointly continuous on a regular chart. -/
theorem SolvesOn.continuousOn_periodicAffine_fields_and_directionalDerivative
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b)) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let P := affinePressure clock center B p
    let J := Icc a b ×ˢ (univ : Set V)
    ContinuousOn (fun q : ℝ × V => W (chart q.2, q.1)) J ∧
      ContinuousOn (fun q : ℝ × V => P (chart q.2, q.1)) J ∧
      ∀ v : ℝ × V → Space, ContinuousOn v J →
        ContinuousOn (fun q : ℝ × V => spatialFDeriv W (chart q.2, q.1) (v q)) J := by
  intro clock B W P J
  let X (q : ℝ × V) := B q.1 (chart q.2) + center q.1
  let Z (q : ℝ × V) : Spacetime := (X q, clock q.1)
  have hc : ContinuousOn center (Icc a b) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  have hBL : ContinuousOn (fun q : ℝ × V => (B q.1).toContinuousLinearMap) J := by
    have h : ContinuousOn (fun q : ℝ × V => (scale : ℝ)⁻¹ • (F q.1).toContinuousLinearMap) J :=
      (he.const_smul ((scale : ℝ)⁻¹)).comp continuous_fst.continuousOn (fun q hq => hq.1)
    simpa only [B, parabolicFrame_toCLM] using h
  have hC : ContinuousOn (fun q : ℝ × V => center q.1) J :=
    hc.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hY : ContinuousOn (fun q : ℝ × V => chart q.2) J :=
    chart.continuous.comp_continuousOn continuous_snd.continuousOn
  have hX : ContinuousOn X J := (hBL.clm_apply hY).add hC
  have hclockC : Continuous clock :=
    continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  have hZ : ContinuousOn Z J := hX.prodMk (hclockC.comp_continuousOn continuous_fst.continuousOn)
  have hZmap : MapsTo Z J (before T) := fun q hq => (mem_before (Z q) T).mpr (hclock hq.1)
  have hphys : ContinuousOn (fun q : ℝ × V => u (Z q)) J :=
    hu.velocitySmooth.continuousOn.comp hZ hZmap
  have hpress : ContinuousOn (fun q : ℝ × V => p (Z q)) J :=
    hu.pressureSmooth.continuousOn.comp hZ hZmap
  have hW : ContinuousOn (fun q : ℝ × V => W (chart q.2, q.1)) J := by
    change ContinuousOn (fun q : ℝ × V => spatialTranspose (B q.1).toContinuousLinearMap (u (Z q))) J
    exact (spatialTranspose.continuous.comp_continuousOn hBL).clm_apply hphys
  have hP : ContinuousOn (fun q : ℝ × V => P (chart q.2, q.1)) J := hpress
  refine ⟨hW, hP, ?_⟩
  intro v hv
  have hdir : ContinuousOn (fun q : ℝ × V => (B q.1 (v q), (0 : ℝ))) J :=
    (hBL.clm_apply hv).prodMk continuousOn_const
  have hderiv : ContinuousOn (fun q : ℝ × V => fderivWithin ℝ u (before T) (Z q)) J :=
    (smooth_fderiv_before hu.velocitySmooth).continuousOn.comp hZ hZmap
  have hgrad : ContinuousOn (fun q : ℝ × V =>
      spatialTranspose (B q.1).toContinuousLinearMap
        (fderivWithin ℝ u (before T) (Z q) (B q.1 (v q), 0))) J :=
    (spatialTranspose.continuous.comp_continuousOn hBL).clm_apply (hderiv.clm_apply hdir)
  apply hgrad.congr
  intro q hq
  exact affineOneForm_spatialFDeriv hu.velocitySmooth clock center B _ (hclock hq.1) (v q)

end NavierStokes
