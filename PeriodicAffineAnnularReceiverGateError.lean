import PeriodicAffineSampledUnweightedReceiver
import PeriodicAnnularBoundaryLayer

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- A single coefficient of the actual cutoff receiver has the cubic
    inverse-scale factor in its Fourier integral. -/
theorem norm_affineHighOutputReceiver_component_le
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space) (center : Space)
    (θ : Space → Space) (q : WaveVector) (i : Fin 3) :
    ‖affineHighOutputReceiver scale e center θ q i‖ ≤
      scale⁻¹ ^ 3 * ∫ y, |e (θ y) i| := by
  let B := scale⁻¹ • e.toContinuousLinearMap
  let g (y : Space) : ℂ := (B (θ y) i : ℝ) * modeCharacter q (B y + center)
  have hg (y : Space) : ‖g y‖ = scale⁻¹ * |e (θ y) i| := by
    simp only [g, B, ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      norm_mul, norm_modeCharacter, mul_one, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le),
      Real.norm_eq_abs]
    rfl
  change ‖star ((↑(scale⁻¹ ^ 2) : ℂ) * ∫ y, g y)‖ ≤ _
  rw [norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ scale⁻¹ ^ 2 * ∫ y, ‖g y‖ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sq_nonneg _)
    _ = _ := by simp_rw [hg, integral_const_mul]; ring

private theorem periodicSolenoidalSectionSignal_sub_coeffs
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (v w : WaveVector → ComplexVelocity) (i : Fin 3) :
    periodicSolenoidalSectionSignal E hE₀ (v - w) i =
      periodicSolenoidalSectionSignal E hE₀ v i - periodicSolenoidalSectionSignal E hE₀ w i := by
  apply Subtype.ext
  change periodicModeSynthesis E (fun n => lerayMode n (v n - w n) i) =
    periodicModeSynthesis E (fun n => lerayMode n (v n) i) - periodicModeSynthesis E (fun n => lerayMode n (w n) i)
  unfold periodicModeSynthesis
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only
  rw [← sub_smul]
  congr 1
  simpa only [lerayModeCLM_apply, Pi.sub_apply] using
    congrArg (fun z : ComplexVelocity => z i) (map_sub (lerayModeCLM n) (v n) (w n))

private theorem sum_periodicDyadicDiscreteGaussianIsometry_sq_le
    (A : Finset GridPhase) (f : PeriodicMeanZeroL2) :
    (∑ z ∈ A, ‖periodicDyadicDiscreteGaussianIsometry f z‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  let a := periodicDyadicDiscreteGaussianIsometry f
  have hSum : Summable (fun z => ‖a z‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
  have hNorm : ‖a‖ ^ 2 = ∑' z, ‖a z‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num) a
  rw [← periodicDyadicDiscreteGaussianIsometry.norm_map f, hNorm]
  exact hSum.sum_le_tsum _ fun _ _ => sq_nonneg _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- Changing the output weights on a finite boundary layer changes the
    sampled coefficients of the same affine receiver by at most the
    layer count times its squared single-mode bound. Both analyses use
    the same finite section and the same selected packet labels. -/
theorem sum_sq_affineHighOutputReceiver_gateDifference_le
    {scale M : ℝ} (hscale : 0 < scale) (hM : 0 ≤ M)
    (e : Space ≃L[ℝ] Space) (center : Space) (θ : Space → Space)
    (hMass : ∀ i : Fin 3, (∫ y, |e (θ y) i|) ≤ M)
    (E D : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (A : Finset GridPhase)
    (p q : WaveVector → ℂ) (hSame : ∀ n ∈ E, n ∉ D → p n = q n)
    (hDiff : ∀ n ∈ E, ‖p n - q n‖ ≤ 1) :
    let v := affineHighOutputReceiver scale e center θ
    let f (p : WaveVector → ℂ) (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (fun n => p n • v n) i
    (∑ i : Fin 3, ∑ z ∈ A, ‖periodicDyadicDiscreteGaussianIsometry (f p i) z -
      periodicDyadicDiscreteGaussianIsometry (f q i) z‖ ^ 2) ≤ 3 * (D.card : ℝ) * (scale⁻¹ ^ 3 * M) ^ 2 := by
  intro v f
  let C := scale⁻¹ ^ 3 * M
  let w (n : WaveVector) := (p n - q n) • v n
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hSignal (i : Fin 3) : f p i - f q i = periodicSolenoidalSectionSignal E hE₀ w i := by
    rw [← periodicSolenoidalSectionSignal_sub_coeffs]
    have hPoint : (fun n => p n • v n) - (fun n => q n • v n) = w := by
      funext n
      exact (sub_smul _ _ _).symm
    rw [hPoint]
  have hRead (i : Fin 3) (z : GridPhase) : periodicDyadicDiscreteGaussianIsometry (f p i) z -
      periodicDyadicDiscreteGaussianIsometry (f q i) z =
      periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal E hE₀ w i) z := by
    rw [← hSignal, map_sub, lp.coeFn_sub, Pi.sub_apply]
  have hVcomp (n : WaveVector) (i : Fin 3) : ‖v n i‖ ≤ C :=
    (norm_affineHighOutputReceiver_component_le hscale e center θ n i).trans
      (mul_le_mul_of_nonneg_left (hMass i) (by positivity))
  have hWcomp (n : WaveVector) (hn : n ∈ E) (i : Fin 3) : ‖w n i‖ ≤ C := by
    change ‖(p n - q n) * v n i‖ ≤ C
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hDiff n hn)).trans (hVcomp n i)
  calc
    _ ≤ ∑ i : Fin 3, ‖periodicSolenoidalSectionSignal E hE₀ w i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp_rw [hRead]
      exact sum_periodicDyadicDiscreteGaussianIsometry_sq_le A _
    _ = ∑ n ∈ E, ∑ i : Fin 3, ‖lerayMode n (w n) i‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => norm_sq_periodicModeSynthesis _ _
    _ ≤ ∑ n ∈ E, ∑ i : Fin 3, ‖w n i‖ ^ 2 :=
      Finset.sum_le_sum fun n _ => sum_sq_norm_lerayMode_le n (w n)
    _ = ∑ n ∈ E ∩ D, ∑ i : Fin 3, ‖w n i‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro n hn hnD
      have hOut : n ∉ D := fun hd => hnD (Finset.mem_inter.mpr ⟨hn, hd⟩)
      simp [w, hSame n hn hOut]
    _ ≤ ∑ _n ∈ E ∩ D, ∑ _i : Fin 3, C ^ 2 := by
      exact Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hWcomp n (Finset.mem_inter.mp hn).1 i) 2
    _ = 3 * ((E ∩ D).card : ℝ) * C ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      gcongr
      exact Finset.inter_subset_right

#print axioms norm_affineHighOutputReceiver_component_le
#print axioms sum_sq_affineHighOutputReceiver_gateDifference_le

end NavierStokes
