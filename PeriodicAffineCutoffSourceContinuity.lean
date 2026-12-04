import PeriodicAffineCutoffSourceChain
import PeriodicAffineCutoffWeakField
import PeriodicLowFrequencyCenterContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 7000000 in
/-- The explicit cutoff momentum source is continuous on a regular
    nondegenerate chart interval. -/
theorem SolvesOn.continuousOn_periodicAffineLowCutoffMomentumSource
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (K : Set V) :
    ContinuousOn (fun z : V × ℝ =>
      periodicAffineLowCutoffMomentumSource ν M scale origin F center χ u p (chart z.1, z.2))
      (K ×ˢ Icc a b) := by
  let J := K ×ˢ Icc a b
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let σ := (scale : ℝ)⁻¹ ^ 2
  let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
  let A (t : ℝ) := fderiv ℝ (U t) (center t)
  let Fp (t : ℝ) := σ • (A t).comp (F t).toContinuousLinearMap
  let Bp (t : ℝ) := (scale : ℝ)⁻¹ • Fp t
  let cp (t : ℝ) := σ • U t (center t)
  let Z (z : V × ℝ) : Spacetime := affineSpacetime clock center B (chart z.1, z.2)
  have hc : ContinuousOn center (Icc a b) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  have hA : ContinuousOn A (Icc a b) :=
    hu.continuousOn_periodicLowFrequencyStrain hν hM hab.le scale center hclock hc
  have hlow : ContinuousOn (fun t => U t (center t)) (Icc a b) :=
    hu.continuousOn_periodicLowFrequencyVelocityAlongCenter hν hM hab.le scale center hclock hc
  have hFp : ContinuousOn Fp (Icc a b) := (hA.clm_comp he).const_smul σ
  have hBp : ContinuousOn Bp (Icc a b) := hFp.const_smul ((scale : ℝ)⁻¹)
  have hcp : ContinuousOn cp (Icc a b) := hlow.const_smul σ
  have hC : ContinuousOn (fun z : V × ℝ => center z.2) J :=
    hc.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hE : ContinuousOn (fun z : V × ℝ => (F z.2).toContinuousLinearMap) J :=
    he.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hBL : ContinuousOn (fun z : V × ℝ => (B z.2).toContinuousLinearMap) J := by
    simpa only [B, parabolicFrame_toCLM] using hE.const_smul ((scale : ℝ)⁻¹)
  have hBpL : ContinuousOn (fun z : V × ℝ => Bp z.2) J :=
    hBp.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hcpL : ContinuousOn (fun z : V × ℝ => cp z.2) J :=
    hcp.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hY : ContinuousOn (fun z : V × ℝ => chart z.1) J :=
    chart.continuous.comp_continuousOn continuous_fst.continuousOn
  have hclockC : Continuous clock :=
    continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  have hZ : ContinuousOn Z J := by
    change ContinuousOn (fun z : V × ℝ => ((B z.2) (chart z.1) + center z.2, clock z.2)) J
    exact ((hBL.clm_apply hY).add hC).prodMk
      (hclockC.comp_continuousOn continuous_snd.continuousOn)
  have hZmap : MapsTo Z J (before T) := fun z hz =>
    (mem_before (Z z) T).mpr (hclock hz.2)
  have hphys : ContinuousOn (fun z : V × ℝ => u (Z z)) J :=
    hu.velocitySmooth.continuousOn.comp hZ hZmap
  have hderiv : ContinuousOn (fun z : V × ℝ => fderivWithin ℝ u (before T) (Z z)) J :=
    (smooth_fderiv_before hu.velocitySmooth).continuousOn.comp hZ hZmap
  have hdir : ContinuousOn (fun z : V × ℝ => (Bp z.2 (chart z.1) + cp z.2, σ)) J :=
    ((hBpL.clm_apply hY).add hcpL).prodMk continuousOn_const
  have hchain : ContinuousOn (fun z : V × ℝ =>
      periodicAffineCutoffChainSource T M scale origin F center χ u (chart z.1, z.2)) J := by
    change ContinuousOn (fun z : V × ℝ => χ (chart z.1) •
      (spatialTranspose (Bp z.2) (u (Z z)) + spatialTranspose (B z.2).toContinuousLinearMap
        (fderivWithin ℝ u (before T) (Z z) (Bp z.2 (chart z.1) + cp z.2, σ)))) J
    exact (hχ.continuous.comp_continuousOn hY).smul
      (((spatialTranspose.continuous.comp_continuousOn hBpL).clm_apply hphys).add
        ((spatialTranspose.continuous.comp_continuousOn hBL).clm_apply (hderiv.clm_apply hdir)))
  apply hchain.congr
  intro z hz
  exact hu.periodicAffineLowCutoffMomentumSource_eq_chain hab scale F center hclock hchart χ hχ
    (chart z.1) hz.2

set_option maxHeartbeats 7000000 in
/-- The exact cutoff momentum equation integrates in time against every
    continuous test on a compact chart region, with source regularity
    derived from the periodic solution and affine chart. -/
theorem SolvesOn.periodicAffineLowCutoffMomentum_weak_time_change_of_regular_chart
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (K : Set V) (hK : IsCompact K) (Φ : V → Space) (hΦ : ContinuousOn Φ K) :
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χ u p
    let f (z : V × ℝ) := dotVelocity (Φ z.1) (χ (chart z.1) • W (chart z.1, z.2))
    let g (z : V × ℝ) := dotVelocity (Φ z.1) (R (chart z.1, z.2))
    (∫ x in K, f (x, b)) - (∫ x in K, f (x, a)) =
      ∫ t in a..b, ∫ x in K, g (x, t) := by
  intro W R f g
  have hR : ContinuousOn (fun z : V × ℝ => R (chart z.1, z.2)) (K ×ˢ Icc a b) :=
    hu.continuousOn_periodicAffineLowCutoffMomentumSource hν hM hab scale F center hclock hchart χ hχ K
  have htest : ContinuousOn (fun z : V × ℝ => Φ z.1) (K ×ˢ Icc a b) :=
    hΦ.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hg : ContinuousOn g (K ×ˢ Icc a b) := by
    change ContinuousOn (fun z : V × ℝ => dotVelocity (Φ z.1) (R (chart z.1, z.2))) _
    unfold dotVelocity
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn htest).mul ((continuous_apply i).comp_continuousOn hR)
  exact hu.periodicAffineLowCutoffMomentum_weak_time_change_of_regular_field hab.le scale F center hclock hchart
    χ hχ K hK Φ hΦ hg

end NavierStokes
