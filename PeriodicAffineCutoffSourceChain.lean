import PeriodicAffineCutoffWeakMomentum

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

/-- The cutoff time derivative obtained directly by differentiating the
    moving chart, before substituting the momentum equation. -/
noncomputable def periodicAffineCutoffChainSource
    (T M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let σ := (scale : ℝ)⁻¹ ^ 2
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
  let A := fderiv ℝ U (center z.2)
  let F' := σ • A.comp (F z.2).toContinuousLinearMap
  let B' := (scale : ℝ)⁻¹ • F'
  let center' := σ • U (center z.2)
  let X := affineSpacetime clock center B z
  χ z.1 • (spatialTranspose B' (u X) +
    spatialTranspose (B z.2).toContinuousLinearMap
      (fderivWithin ℝ u (before T) X (B' z.1 + center', σ)))

set_option maxHeartbeats 6000000 in
/-- On a nondegenerate chart interval, the explicit cutoff momentum
    source agrees with the direct chain-rule time derivative. -/
theorem SolvesOn.periodicAffineLowCutoffMomentumSource_eq_chain
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (y : Space) {t : ℝ} (ht : t ∈ Icc a b) :
    periodicAffineLowCutoffMomentumSource ν M scale origin F center χ u p (y, t) =
      periodicAffineCutoffChainSource T M scale origin F center χ u (y, t) := by
  let J := Icc a b
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let σ := (scale : ℝ)⁻¹ ^ 2
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
  let A := fderiv ℝ U (center t)
  let F' := σ • A.comp (F t).toContinuousLinearMap
  let B' := (scale : ℝ)⁻¹ • F'
  let c' := σ • U (center t)
  let X := affineSpacetime clock center B (y, t)
  let W := affineOneForm clock center B u
  let Vcut : Velocity := fun z => χ z.1 • W z
  have hclock' : HasDerivWithinAt clock σ J t :=
    (physicalTime_hasDerivAt scale origin t).hasDerivWithinAt
  have hc : HasDerivWithinAt center c' J t := (hchart t ht).1
  have hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J t := (hchart t ht).2
  have hB : HasDerivWithinAt (fun s => (B s).toContinuousLinearMap) B' J t := by
    simpa only [B, B', parabolicFrame_toCLM] using hF.const_smul ((scale : ℝ)⁻¹)
  have hpos : HasDerivWithinAt (fun s => affineSpacetime clock center B (y, s))
      (B' y + c', σ) J t := by
    have hlin : HasDerivWithinAt (fun s => B s y) (B' y) J t := by
      simpa only [map_zero, add_zero] using hB.clm_apply (hasDerivWithinAt_const t J y)
    exact (hlin.add hc).prodMk hclock'
  have hx : X ∈ before T := (mem_before X T).mpr (hclock ht)
  have hphys : HasDerivWithinAt (fun s => u (affineSpacetime clock center B (y, s)))
      (fderivWithin ℝ u (before T) X (B' y + c', σ)) J t :=
    ((hu.velocitySmooth.differentiableOn (by simp)) X hx).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hpos (fun s hs => (mem_before _ T).mpr (hclock hs))
  have htranspose : HasDerivWithinAt (fun s => spatialTranspose (B s).toContinuousLinearMap)
      (spatialTranspose B') J t :=
    spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt t hB
  have hW := htranspose.clm_apply hphys
  change HasDerivWithinAt (fun s => W (y, s))
    (spatialTranspose B' (u X) + spatialTranspose (B t).toContinuousLinearMap
      (fderivWithin ℝ u (before T) X (B' y + c', σ))) J t at hW
  have hchain := hW.const_smul (χ y)
  change HasDerivWithinAt (fun s => Vcut (y, s))
    (periodicAffineCutoffChainSource T M scale origin F center χ u (y, t)) J t at hchain
  have hmomentum := hu.parabolicOneForm_lowFrequency_cutoff_hasDerivWithinAt
    scale F center ht hclock (hchart t ht).1 (hchart t ht).2 χ hχ y
  change HasDerivWithinAt (fun s => Vcut (y, s))
    (periodicAffineLowCutoffMomentumSource ν M scale origin F center χ u p (y, t)) J t at hmomentum
  have heq := (uniqueDiffOn_Icc hab).eq ht hmomentum hchain
  have hvalue := congrArg (fun L : ℝ →L[ℝ] Space => L 1) heq
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hvalue

end NavierStokes
