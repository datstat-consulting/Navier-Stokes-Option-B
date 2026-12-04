import PeriodicAffineRetainedCrossings
import PeriodicFloorTaylorSource

open MeasureTheory Set

namespace NavierStokes

/-- A real spatial linear map, expressed on the coordinate basis, acts
    complex-linearly after embedding its real argument in `ℂ³`. -/
theorem complex_coordinate_linearMap (A : Space →L[ℝ] Space) (v : Space) (i : Fin 3) :
    (A v i : ℂ) = ∑ j : Fin 3, (v j : ℂ) * (A (basis j) i : ℂ) := by
  have hv : (∑ j : Fin 3, v j • basis j) = v := by
    ext i
    simp [basis, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hv, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem fderiv_affineScalarPolynomial_apply (D : Finset WaveVector) (d : WaveVector → ℂ)
    (x y : Space) :
    fderiv ℝ (scalarPolynomial D d) x y = ∑ n ∈ D, d n * (modeCharacter n x * modePhase n y) := by
  have hn (n : WaveVector) : HasFDerivAt (fun z => d n * modeCharacter n z)
      ((d n * modeCharacter n x) • modePhase n) x := by
    have h := (hasFDerivAt_modeCharacter n x).const_mul (d n)
    convert h using 1
    exact ContinuousLinearMap.ext fun z => mul_assoc _ _ _
  have hd : fderiv ℝ (scalarPolynomial D d) x = ∑ n ∈ D, (d n * modeCharacter n x) • modePhase n :=
    (HasFDerivAt.fun_sum fun n _ => hn n).fderiv
  rw [hd, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_assoc]

private theorem complex_lowFrequencyVelocity_apply {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (M : ℝ) (x : Space) (j : Fin 3) :
    (periodicLowFrequencyVelocity M u x j : ℂ) =
      scalarPolynomial (annularCutoffModes M) (fun n => velocityFourierCoeff u n j) x := by
  classical
  let D := annularCutoffModes M
  let c (n : WaveVector) := if n ∈ D then velocityFourierCoeff u n else 0
  have hc : Summable (fun n => ‖c n‖) :=
    summable_of_ne_finset_zero (s := D) fun n hn => by simp [c, hn]
  have hreal (n : WaveVector) : c (-n) = conjugateVelocity (c n) := by
    have hneg : -n ∈ D ↔ n ∈ D := by
      simp only [D, mem_annularCutoffModes, neg_ne_zero, frequencyMagnitude_neg]
    by_cases hn : n ∈ D
    · simpa only [c, if_pos hn, if_pos (hneg.mpr hn)] using velocityFourierCoeff_hermitian hu n
    · simp only [c, if_neg hn, if_neg (fun h => hn (hneg.mp h)), conjugateVelocity_zero]
  have hf : velocityFourierSeries c x j = scalarPolynomial D (fun n => velocityFourierCoeff u n j) x := by
    change (∑' n, c n j * modeCharacter n x) = _
    rw [tsum_eq_sum (s := D) fun n hn => by simp [c, hn]]
    exact Finset.sum_congr rfl fun n hn => by simp [c, hn]
  apply Complex.ext
  · simp [periodicLowFrequencyVelocity]
  · rw [← hf, Complex.ofReal_im, velocityFourierSeries_im_zero hc hreal]

/-- The affine strain of the low field is a finite Fourier sum in the
    physical velocity coefficients. -/
theorem complex_fderiv_lowFrequencyVelocity_apply {u : Space → Space}
    (hu : SmoothPeriodicSolenoidal u) (M : ℝ) (center y : Space) (i : Fin 3) :
    (fderiv ℝ (periodicLowFrequencyVelocity M u) center y i : ℂ) =
      ∑ n ∈ annularCutoffModes M, velocityFourierCoeff u n i * (modeCharacter n center * modePhase n y) := by
  let U := periodicLowFrequencyVelocity M u
  let d (n : WaveVector) := velocityFourierCoeff u n i
  let D := annularCutoffModes M
  let P := scalarPolynomial D d
  let L := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)
  have hLU : L ∘ U = P := funext fun y => complex_lowFrequencyVelocity_apply hu M y i
  have hDeriv : fderiv ℝ P center = L.comp (fderiv ℝ U center) := by
    rw [← hLU]
    exact (L.hasFDerivAt.comp center
      (((smooth_periodicLowFrequencyVelocity M u).differentiable (by simp) center).hasFDerivAt)).fderiv
  have hApply : (fderiv ℝ U center y i : ℂ) = fderiv ℝ P center y :=
    (congrArg (fun A : Space →L[ℝ] ℂ => A y) hDeriv).symm
  exact hApply.trans (fderiv_affineScalarPolynomial_apply D d center y)

end NavierStokes
