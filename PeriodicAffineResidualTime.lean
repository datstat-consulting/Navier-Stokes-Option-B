import PeriodicAffineResidualSource

open MeasureTheory Set

namespace NavierStokes

private theorem continuousOn_affineTimeLift {I : Set ℝ} {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : ContinuousOn f I) :
    ContinuousOn (fun z : ℝ × Space => f z.1) (I ×ˢ (univ : Set Space)) :=
  hf.comp continuous_fst.continuousOn (fun _ hz => hz.1)

/-- The physical two-input kernel varies continuously with the chart on
    a compact regular window. -/
theorem continuousOn_affineResidualSourceKernel {I : Set ℝ}
    (a : ℝ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) (z : PeriodicSourceIndex) :
    ContinuousOn (fun t => affineResidualSourceKernel a (e t) (center t) Ψ z) I := by
  let J := I ×ˢ (univ : Set Space)
  let B (t : ℝ) : Space →L[ℝ] Space := a⁻¹ • (e t).toContinuousLinearMap
  let X (v : ℝ × Space) := center v.1 + B v.1 v.2
  have hE : ContinuousOn (fun v : ℝ × Space => (e v.1).toContinuousLinearMap) J := continuousOn_affineTimeLift he
  have hEi : ContinuousOn (fun v : ℝ × Space => (e v.1).symm.toContinuousLinearMap) J :=
    continuousOn_affineTimeLift (continuousOn_affineFrame_inverse he)
  have hB : ContinuousOn (fun v : ℝ × Space => B v.1) J := continuousOn_affineTimeLift (he.const_smul _)
  have hC : ContinuousOn (fun v : ℝ × Space => center v.1) J := continuousOn_affineTimeLift hc
  have hX : ContinuousOn X J := hC.add (hB.clm_apply continuous_snd.continuousOn)
  have hψ : ContinuousOn (fun v : ℝ × Space => Ψ v.2) J :=
    hΨ.continuous.comp_continuousOn continuous_snd.continuousOn
  have hD : ContinuousOn (fun v : ℝ × Space => fderiv ℝ Ψ v.2) J :=
    (hΨ.continuous_fderiv one_ne_zero).comp_continuousOn continuous_snd.continuousOn
  have hP : ContinuousOn (fun v : ℝ × Space => B v.1 ((e v.1).symm (basis z.1.2))) J :=
    hB.clm_apply (hEi.clm_apply continuousOn_const)
  have hQ : ContinuousOn (fun v : ℝ × Space => B v.1 ((fderiv ℝ Ψ v.2) ((e v.1).symm (basis z.1.2)))) J :=
    hB.clm_apply (hD.clm_apply (hEi.clm_apply continuousOn_const))
  have hphase : ContinuousOn (fun v : ℝ × Space => modePhase z.1.1 (e v.1 (Ψ v.2))) J :=
    (modePhase z.1.1).continuous.comp_continuousOn (hE.clm_apply hψ)
  have hcharC : ContinuousOn (fun v : ℝ × Space => modeCharacter z.1.1 (center v.1)) J :=
    (smooth_modeCharacter z.1.1).continuous.comp_continuousOn hC
  have hcharX : ContinuousOn (fun v : ℝ × Space => modeCharacter z.1.1 (X v)) J :=
    (smooth_modeCharacter z.1.1).continuous.comp_continuousOn hX
  have hrem : ContinuousOn (fun v : ℝ × Space => modeCharacterTaylorRemainder z.1.1 (center v.1) (X v)) J := by
    unfold modeCharacterTaylorRemainder
    exact (hcharX.sub hcharC).sub (hcharC.mul ((modePhase z.1.1).continuous.comp_continuousOn (hX.sub hC)))
  have hsecond : ContinuousOn (fun v : ℝ × Space => modeCharacter z.2.1 (B v.1 v.2 + center v.1)) J :=
    (smooth_modeCharacter z.2.1).continuous.comp_continuousOn ((hB.clm_apply continuous_snd.continuousOn).add hC)
  let f (t : ℝ) (y : Space) := affineResidualReceiverKernel a (e t) (center t) Ψ z.1.1 z.1.2 y z.2.2 *
    modeCharacter z.2.1 (B t y + center t)
  have hf : ContinuousOn f.uncurry J := by
    dsimp only [f, affineResidualReceiverKernel, B, X] at *
    exact (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_apply _).comp_continuousOn hP))).mul (hcharC.mul hphase)).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_apply _).comp_continuousOn hQ))).mul hrem)).mul hsecond
  have hzero (t : ℝ) (y : Space) (_ : t ∈ I) (hy : y ∉ tsupport Ψ) : f t y = 0 := by
    simp [f, affineResidualReceiverKernel, image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy]
  exact continuousOn_integral_of_compact_support hΨc hf hzero

end NavierStokes
