import PeriodicMovingTaylorPairing

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- Pull a physical covector test back to the moving affine chart. -/
noncomputable def affinePullbackMovingTest (scale : ℝˣ) (origin : ℝ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (t : ℝ) (y : Space) : Space :=
  spatialTranspose (e t).toContinuousLinearMap
    (Ψ (physicalTime scale origin t) (center t + ((scale : ℝ)⁻¹ • (e t y))))

set_option maxHeartbeats 2500000 in
/-- Pullback preserves spatial C¹ regularity and joint continuity of the
    spatial derivative along a continuous affine frame. -/
theorem affinePullbackMovingTest_regular {I : Set ℝ} {r s origin : ℝ}
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    (hclock : MapsTo (physicalTime scale origin) I (Icc r s))
    (Ψ : ℝ → Space → Space) (hΨsmooth : ∀ t ∈ Icc r s, ContDiff ℝ 1 (Ψ t))
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) ((Icc r s) ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2)
      ((Icc r s) ×ˢ (univ : Set Space))) :
    (∀ t ∈ I, ContDiff ℝ 1 (affinePullbackMovingTest scale origin center e Ψ t)) ∧
    ContinuousOn (fun z : ℝ × Space => affinePullbackMovingTest scale origin center e Ψ z.1 z.2)
      (I ×ˢ (univ : Set Space)) ∧
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ (affinePullbackMovingTest scale origin center e Ψ z.1) z.2)
      (I ×ˢ (univ : Set Space)) := by
  let J := I ×ˢ (univ : Set Space)
  let A (t : ℝ) : Space →L[ℝ] Space := (scale : ℝ)⁻¹ • (e t).toContinuousLinearMap
  let D (t : ℝ) : Space →L[ℝ] Space := spatialTranspose (e t).toContinuousLinearMap
  let X (z : ℝ × Space) := center z.1 + A z.1 z.2
  let Y (z : ℝ × Space) := (physicalTime scale origin z.1, X z)
  have hA : ContinuousOn A I := he.const_smul _
  have hD : ContinuousOn D I := spatialTranspose.continuous.comp_continuousOn he
  have hAlift : ContinuousOn (fun z : ℝ × Space => A z.1) J :=
    hA.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hDlift : ContinuousOn (fun z : ℝ × Space => D z.1) J :=
    hD.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hclift : ContinuousOn (fun z : ℝ × Space => center z.1) J :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hX : ContinuousOn X J := hclift.add (hAlift.clm_apply continuous_snd.continuousOn)
  have htime : Continuous (physicalTime scale origin) := by
    exact continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  have hY : ContinuousOn Y J := ((htime.comp continuous_fst).continuousOn).prodMk hX
  have hYmap : MapsTo Y J ((Icc r s) ×ˢ (univ : Set Space)) := fun z hz => ⟨hclock hz.1, mem_univ _⟩
  have hΨlift := hΨ.comp hY hYmap
  have hDΨlift := hDΨ.comp hY hYmap
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    change ContDiff ℝ 1 (fun y => D t (Ψ (physicalTime scale origin t) (center t + A t y)))
    have hmap : ContDiff ℝ 1 (fun y : Space => center t + A t y) := contDiff_const.add (A t).contDiff
    exact (D t).contDiff.comp ((hΨsmooth _ (hclock ht)).comp hmap)
  · exact hDlift.clm_apply hΨlift
  · have hderiv (z : ℝ × Space) (hz : z ∈ J) :
        fderiv ℝ (affinePullbackMovingTest scale origin center e Ψ z.1) z.2 =
          (D z.1).comp ((fderiv ℝ (Ψ (physicalTime scale origin z.1)) (X z)).comp (A z.1)) := by
      have hXderiv : HasFDerivAt (fun y => center z.1 + A z.1 y) (A z.1) z.2 :=
        (A z.1).hasFDerivAt.const_add _
      exact ((D z.1).hasFDerivAt.comp z.2
        (((hΨsmooth _ (hclock hz.1)).differentiable one_ne_zero (X z)).hasFDerivAt.comp z.2 hXderiv)).fderiv
    apply ContinuousOn.congr ((hDlift.clm_comp hDΨlift).clm_comp hAlift)
    intro z hz
    exact hderiv z hz

end NavierStokes
