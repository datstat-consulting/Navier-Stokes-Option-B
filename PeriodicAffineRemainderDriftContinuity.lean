import PeriodicAffineHighConvectionContinuity

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The low-frequency Taylor remainder drift is jointly continuous in
    space and time on a regular affine chart. -/
theorem SolvesOn.continuousOn_periodicAffine_remainderDrift
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b)) :
    ContinuousOn (fun q : ℝ × V => parabolicAffineRemainderDrift scale (F q.1)
      (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin q.1)))
      (center q.1) (chart q.2)) (Icc a b ×ˢ univ) := by
  let J := Icc a b ×ˢ (univ : Set V)
  let B := parabolicFrame (fun _ => scale) F
  let X (q : ℝ × V) := B q.1 (chart q.2) + center q.1
  let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))
  let A (t : ℝ) := fderiv ℝ (U t) (center t)
  have hc : ContinuousOn center (Icc a b) := fun t ht => (hchart t ht).1.continuousWithinAt
  obtain ⟨_hFderiv, hF, hFinv, _hFprime, _hAinv⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  have hBL : ContinuousOn (fun q : ℝ × V => (B q.1).toContinuousLinearMap) J := by
    have h : ContinuousOn (fun q : ℝ × V => (scale : ℝ)⁻¹ • (F q.1).toContinuousLinearMap) J :=
      (hF.const_smul ((scale : ℝ)⁻¹)).comp continuous_fst.continuousOn (fun q hq => hq.1)
    simpa only [B, parabolicFrame_toCLM] using h
  have hC : ContinuousOn (fun q : ℝ × V => center q.1) J :=
    hc.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hY : ContinuousOn (fun q : ℝ × V => chart q.2) J :=
    chart.continuous.comp_continuousOn continuous_snd.continuousOn
  have hBY : ContinuousOn (fun q : ℝ × V => B q.1 (chart q.2)) J := hBL.clm_apply hY
  have hX : ContinuousOn X J := hBY.add hC
  have hlow : ContinuousOn (fun q : ℝ × V => U q.1 (X q)) J :=
    hu.continuousOn_periodicLowFrequencyVelocityAlongChart hν hM hab scale hclock X hX
  have hcenter : ContinuousOn (fun q : ℝ × V => U q.1 (center q.1)) J :=
    (hu.continuousOn_periodicLowFrequencyVelocityAlongCenter hν hM hab scale center hclock hc).comp
      continuous_fst.continuousOn (fun q hq => hq.1)
  have hA : ContinuousOn A (Icc a b) :=
    hu.continuousOn_periodicLowFrequencyStrain hν hM hab scale center hclock hc
  have hAJ : ContinuousOn (fun q : ℝ × V => A q.1) J :=
    hA.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hInv : ContinuousOn (fun q : ℝ × V => (F q.1).symm.toContinuousLinearMap) J :=
    hFinv.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hrem : ContinuousOn (fun q : ℝ × V =>
      U q.1 (X q) - U q.1 (center q.1) - A q.1 (B q.1 (chart q.2))) J :=
    (hlow.sub hcenter).sub (hAJ.clm_apply hBY)
  have hresult : ContinuousOn (fun q : ℝ × V =>
      (scale : ℝ)⁻¹ • (F q.1).symm (U q.1 (X q) - U q.1 (center q.1) - A q.1 (B q.1 (chart q.2)))) J :=
    (hInv.clm_apply hrem).const_smul ((scale : ℝ)⁻¹)
  apply hresult.congr
  intro q _
  simp only [parabolicAffineRemainderDrift, spatialAffineRemainder, X, U, A, B, parabolicFrame_apply]
  congr 2
  rw [add_comm]

end NavierStokes
