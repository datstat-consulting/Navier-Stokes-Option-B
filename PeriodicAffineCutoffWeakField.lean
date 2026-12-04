import PeriodicAffineCutoffWeakMomentum

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 6000000 in
/-- The tested cutoff one-form is jointly continuous on a compact chart
    region whenever the periodic solution and its affine chart are regular. -/
theorem SolvesOn.continuousOn_periodicAffineLowCutoff_testField
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : Space → ℝ) (hχ : Continuous χ)
    (K : Set V) (Φ : V → Space) (hΦ : ContinuousOn Φ K) :
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    ContinuousOn (fun z : V × ℝ => dotVelocity (Φ z.1)
      (χ (chart z.1) • W (chart z.1, z.2))) (K ×ˢ Icc a b) := by
  intro W
  let J := K ×ˢ Icc a b
  let B := parabolicFrame (fun _ => scale) F
  let clock := physicalTime scale origin
  have hc : ContinuousOn center (Icc a b) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  have hC : ContinuousOn (fun z : V × ℝ => center z.2) J :=
    hc.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hE : ContinuousOn (fun z : V × ℝ => (F z.2).toContinuousLinearMap) J :=
    he.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hB : ContinuousOn (fun z : V × ℝ => (B z.2).toContinuousLinearMap) J := by
    simpa only [B, parabolicFrame_toCLM] using hE.const_smul ((scale : ℝ)⁻¹)
  have hY : ContinuousOn (fun z : V × ℝ => chart z.1) J :=
    chart.continuous.comp_continuousOn continuous_fst.continuousOn
  have hclockC : Continuous clock :=
    continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  let Z (z : V × ℝ) : Spacetime := affineSpacetime clock center B (chart z.1, z.2)
  have hZ : ContinuousOn Z J := by
    change ContinuousOn (fun z : V × ℝ =>
      ((B z.2) (chart z.1) + center z.2, clock z.2)) J
    exact ((hB.clm_apply hY).add hC).prodMk
      (hclockC.comp_continuousOn continuous_snd.continuousOn)
  have hZmap : MapsTo Z J (before T) := fun z hz =>
    (mem_before (Z z) T).mpr (hclock hz.2)
  have hU : ContinuousOn (fun z : V × ℝ => u (Z z)) J :=
    hu.velocitySmooth.continuousOn.comp hZ hZmap
  have hW : ContinuousOn (fun z : V × ℝ => W (chart z.1, z.2)) J := by
    change ContinuousOn (fun z : V × ℝ =>
      spatialTranspose (B z.2).toContinuousLinearMap (u (Z z))) J
    exact (spatialTranspose.continuous.comp_continuousOn hB).clm_apply hU
  have hcut : ContinuousOn (fun z : V × ℝ => χ (chart z.1) • W (chart z.1, z.2)) J :=
    (hχ.comp_continuousOn hY).smul hW
  have htest : ContinuousOn (fun z : V × ℝ => Φ z.1) J :=
    hΦ.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  change ContinuousOn (fun z : V × ℝ => dotVelocity (Φ z.1)
    (χ (chart z.1) • W (chart z.1, z.2))) J
  unfold dotVelocity
  exact continuousOn_finset_sum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn htest).mul ((continuous_apply i).comp_continuousOn hcut)

set_option maxHeartbeats 6000000 in
/-- The weak time equation uses the actual chart field; only continuity
    of its explicit tested momentum source remains to be supplied. -/
theorem SolvesOn.periodicAffineLowCutoffMomentum_weak_time_change_of_regular_field
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b) (scale : ℝˣ)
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
    ContinuousOn g (K ×ˢ Icc a b) →
      (∫ x in K, f (x, b)) - (∫ x in K, f (x, a)) =
        ∫ t in a..b, ∫ x in K, g (x, t) := by
  intro W R f g hg
  exact hu.periodicAffineLowCutoffMomentum_weak_time_change hab scale F center hclock hchart χ hχ K hK Φ
    (hu.continuousOn_periodicAffineLowCutoff_testField scale F center hclock hchart χ hχ.continuous K Φ hΦ) hg

end NavierStokes
