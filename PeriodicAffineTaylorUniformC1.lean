import PeriodicMovingTaylorC1FromChart
import PeriodicAffineReceiverPullback

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- A bounded affine frame carries the mask-independent physical C¹
    estimate to every pulled-back Taylor receiver on the chart window. -/
theorem SolvesOn.exists_uniform_affineTaylorReceiver_C1
    {T ν r s radius l h origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T)
    (M : ℝ) (N : ℕ) (chart : FloorTaylorChart r s radius)
    (hχsmooth : ∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x)))
    (hDχ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
      (Icc r s ×ˢ (univ : Set Space)))
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc l h) (Icc r s))
    (E₀ : ℝ) (hE₀ : 0 ≤ E₀) (hframe : ∀ t ∈ Icc l h, ‖(e t).toContinuousLinearMap‖ ≤ E₀) :
    ∃ D > (0 : ℝ), ∀ t ∈ Icc l h, ∀ (K : Finset ℤ) (E : Finset WaveVector) (L : ℝ)
      (test : PeriodicRetainedTransitionTest K N E L) (y : Space),
      let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
      let Ψ := affinePullbackMovingTest scale origin center e (test.movingTaylorReceiverAt chart M c)
      ‖Ψ t y‖ ≤ D ∧ ‖fderiv ℝ (Ψ t) y‖ ≤ D := by
  obtain ⟨B, hB, hphysical⟩ := hu.exists_uniform_movingTaylorReceiver_C1 hν M N chart hχsmooth hDχ
  let X := ‖spatialTranspose‖ * E₀
  let Y := ‖(scale : ℝ)⁻¹‖ * E₀
  let D := 1 + X * B + X * B * Y
  have hX : 0 ≤ X := by dsimp only [X]; exact mul_nonneg (norm_nonneg spatialTranspose) hE₀
  have hY : 0 ≤ Y := mul_nonneg (norm_nonneg _) hE₀
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro t ht K E L test y c Ψ
  let q := physicalTime scale origin t
  let R := test.movingTaylorReceiverAt chart M c
  let A : Space →L[ℝ] Space := (scale : ℝ)⁻¹ • (e t).toContinuousLinearMap
  let G : Space →L[ℝ] Space := spatialTranspose (e t).toContinuousLinearMap
  let x := center t + A y
  have hq : q ∈ Icc r s := hclock ht
  have hqreg : q ∈ Ico 0 T := ⟨hr.trans hq.1, hq.2.trans_lt hs⟩
  obtain ⟨hR, hDR⟩ := hphysical q hqreg hq K E L test x
  have hG : ‖G‖ ≤ X := (spatialTranspose.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hframe t ht) (norm_nonneg _))
  have hA : ‖A‖ ≤ Y := by
    dsimp only [A, Y]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hframe t ht) (norm_nonneg _)
  have hval : ‖Ψ t y‖ ≤ X * B :=
    (G.le_opNorm (R q x)).trans (mul_le_mul hG hR (norm_nonneg _) hX)
  have hχslice : ContDiff ℝ ∞ (fun z => chart.cutoff (q, z)) := hχsmooth q
  have hRsmooth : ContDiff ℝ ∞ (R q) := hχslice.smul
    (smooth_periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector (c q))
  have hderiv : fderiv ℝ (Ψ t) y = G.comp ((fderiv ℝ (R q) x).comp A) := by
    have hx : HasFDerivAt (fun z => center t + A z) A y := A.hasFDerivAt.const_add _
    exact (G.hasFDerivAt.comp y (((hRsmooth.differentiable (by simp)) x).hasFDerivAt.comp y hx)).fderiv
  have hgrad : ‖fderiv ℝ (Ψ t) y‖ ≤ X * B * Y := by
    rw [hderiv]
    calc
      _ ≤ ‖G‖ * (‖fderiv ℝ (R q) x‖ * ‖A‖) :=
        (G.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
          ((fderiv ℝ (R q) x).opNorm_comp_le A) (norm_nonneg _))
      _ ≤ X * (B * Y) := by gcongr
      _ = _ := by ring
  exact ⟨hval.trans (by dsimp only [D]; nlinarith [mul_nonneg (mul_nonneg hX hB.le) hY]),
    hgrad.trans (by dsimp only [D]; nlinarith [mul_nonneg hX hB.le])⟩

end NavierStokes
