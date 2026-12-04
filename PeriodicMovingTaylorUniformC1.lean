import PeriodicTaylorReceiverSpatialBound
import PeriodicTaylorReceiverDerivativeEnergy

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- A smooth cutoff and initial energy give a common C¹ bound for every
    localized retained Taylor receiver, independently of its mask. -/
theorem SolvesOn.exists_uniform_movingTaylorReceiver_C1_of_energy
    {T ν r s radius : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (M : ℝ) (N : ℕ)
    (chart : FloorTaylorChart r s radius)
    (hχsmooth : ∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x)))
    (Q₀ Q₁ : ℝ) (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁)
    (hχ : ∀ t ∈ Icc r s, ∀ x, |chart.cutoff (t, x)| ≤ Q₀)
    (hDχ : ∀ t ∈ Icc r s, ∀ x, ‖fderiv ℝ (fun y => chart.cutoff (t, y)) x‖ ≤ Q₁) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T, t ∈ Icc r s → ∀ (K : Finset ℤ) (E : Finset WaveVector) (L : ℝ)
      (test : PeriodicRetainedTransitionTest K N E L) (x : Space),
      let c (q : ℝ) := velocityFourierCoeff (fun y => u (y, q))
      ‖test.movingTaylorReceiverAt chart M c t x‖ ≤ D ∧
      ‖fderiv ℝ (test.movingTaylorReceiverAt chart M c t) x‖ ≤ D := by
  obtain ⟨B₀, hB₀, hR₀⟩ := hu.exists_uniform_taylorReceiver_pointwise_of_energy hν M N
  obtain ⟨B₁, hB₁, hR₁⟩ := hu.exists_uniform_taylorReceiver_derivative_of_energy hν M N
  let D := 1 + Q₀ * B₀ + Q₀ * B₁ + Q₁ * B₀
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro t ht ht' K E L test x c
  let χ (y : Space) := chart.cutoff (t, y)
  let R := periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
    test.maskBound test.selector (c t)
  have hS (l : ℕ) (hl : l ∈ test.shells) : l ≤ N := (test.shellsBelow l hl).le
  have hRbound : ‖R x‖ ≤ B₀ := hR₀ t ht K test.shells E test.zeroNotMem test.sectionCovered hS
    test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector test.selectorBound x
  have hDRbound : ‖fderiv ℝ R x‖ ≤ B₁ := hR₁ t ht K test.shells E test.zeroNotMem test.sectionCovered hS
    test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector test.selectorBound x
  have hχbound : ‖χ x‖ ≤ Q₀ := by simpa only [χ, Real.norm_eq_abs] using hχ t ht' x
  have hDχbound : ‖fderiv ℝ χ x‖ ≤ Q₁ := hDχ t ht' x
  have hχR : ‖χ x • R x‖ ≤ Q₀ * B₀ := by
    rw [norm_smul]
    exact mul_le_mul hχbound hRbound (norm_nonneg _) hQ₀
  have hχDR : ‖χ x • fderiv ℝ R x‖ ≤ Q₀ * B₁ := by
    rw [norm_smul]
    exact mul_le_mul hχbound hDRbound (norm_nonneg _) hQ₀
  have hDχR : ‖(fderiv ℝ χ x).smulRight (R x)‖ ≤ Q₁ * B₀ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hQ₁ hB₀.le)
    intro v
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc
      _ ≤ (Q₁ * ‖v‖) * B₀ :=
        mul_le_mul (((fderiv ℝ χ x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hDχbound (norm_nonneg _))) hRbound (norm_nonneg _) (mul_nonneg hQ₁ (norm_nonneg _))
      _ = (Q₁ * B₀) * ‖v‖ := by ring
  have hderiv : fderiv ℝ (test.movingTaylorReceiverAt chart M c t) x =
      χ x • fderiv ℝ R x + (fderiv ℝ χ x).smulRight (R x) := by
    change fderiv ℝ (fun y => χ y • R y) x = _
    exact fderiv_fun_smul ((hχsmooth t).differentiable (by simp) x)
      ((smooth_periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
        test.maskBound test.selector (c t)).differentiable (by simp) x)
  constructor
  · exact hχR.trans (by dsimp only [D]; nlinarith [mul_nonneg hQ₀ hB₁.le, mul_nonneg hQ₁ hB₀.le])
  · rw [hderiv]
    exact (norm_add_le _ _).trans ((add_le_add hχDR hDχR).trans (by dsimp only [D]; nlinarith [mul_nonneg hQ₀ hB₀.le]))

end NavierStokes
