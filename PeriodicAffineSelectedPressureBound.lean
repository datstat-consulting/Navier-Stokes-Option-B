import PeriodicAffineFourierSampling
import PeriodicAffineHighReceiverPressure

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- The selected pressure coefficient is uniformly bounded by the
    product of the retained velocity square sums. -/
theorem norm_periodicSelectedPressureCoeff_le
    (N K : Finset WaveVector) (a b : WaveVector → ComplexVelocity)
    (hb : ∀ n ∉ K, b n = 0) (q : WaveVector) :
    ‖periodicSelectedPressureCoeff N a b q‖ ≤
      9 * Real.sqrt (∑ n ∈ N, ‖a n‖ ^ 2) * Real.sqrt (∑ n ∈ K, ‖b n‖ ^ 2) := by
  classical
  by_cases hq : q = 0
  · subst q
    simp only [periodicSelectedPressureCoeff, waveDot_zero_mode, mul_zero,
      Finset.sum_const_zero, neg_zero, zero_div, norm_zero]
    positivity
  have hL : 0 < waveLengthSq q := waveLengthSq_pos hq
  let bEnergy (n : WaveVector) := ‖b n‖ ^ 2
  have hzero (n : WaveVector) (hn : n ∉ K) : bEnergy n = 0 := by simp [bEnergy, hb n hn]
  have hsum : Summable bEnergy := summable_of_ne_finset_zero (s := K) hzero
  let shift : WaveVector ≃ WaveVector := Equiv.subLeft q
  have hshift : (∑ n ∈ N, ‖b (q - n)‖ ^ 2) ≤ ∑ n ∈ K, ‖b n‖ ^ 2 := by
    change (∑ n ∈ N, bEnergy (shift n)) ≤ ∑ n ∈ K, bEnergy n
    have heq : (∑ n ∈ N.image shift, bEnergy n) = ∑ n ∈ N, bEnergy (shift n) :=
      Finset.sum_image shift.injective.injOn
    have htotal : (∑' n, bEnergy n) = ∑ n ∈ K, bEnergy n := tsum_eq_sum hzero
    rw [← heq, ← htotal]
    exact hsum.sum_le_tsum _ fun _ _ => sq_nonneg _
  have hC := (Real.sum_mul_le_sqrt_mul_sqrt N (fun n => ‖a n‖) (fun n => ‖b (q - n)‖)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hshift) (Real.sqrt_nonneg _))
  have hterm (n : WaveVector) :
      ‖waveDot q (a n) * waveDot q (b (q - n))‖ ≤
        (9 * waveLengthSq q) * (‖a n‖ * ‖b (q - n)‖) := by
    rw [norm_mul]
    calc
      _ ≤ (3 * Real.sqrt (waveLengthSq q) * ‖a n‖) *
          (3 * Real.sqrt (waveLengthSq q) * ‖b (q - n)‖) :=
        mul_le_mul (norm_waveDot_le q (a n)) (norm_waveDot_le q (b (q - n)))
          (norm_nonneg _) (by positivity)
      _ = _ := by
        conv_rhs => rw [← Real.sq_sqrt hL.le]
        ring
  unfold periodicSelectedPressureCoeff
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL.le]
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ ∑ n ∈ N, (9 * waveLengthSq q) * (‖a n‖ * ‖b (q - n)‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hterm n)
    _ = (9 * waveLengthSq q) * ∑ n ∈ N, ‖a n‖ * ‖b (q - n)‖ :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (9 * waveLengthSq q) *
        (Real.sqrt (∑ n ∈ N, ‖a n‖ ^ 2) * Real.sqrt (∑ n ∈ K, ‖b n‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by ring

/-- Square-summing the selected pressure over a finite output section
    keeps the output-volume factor explicit. -/
theorem sqrt_sum_sq_norm_periodicSelectedPressureCoeff_le
    (E N K : Finset WaveVector) (a b : WaveVector → ComplexVelocity)
    (hb : ∀ n ∉ K, b n = 0) :
    Real.sqrt (∑ q ∈ E, ‖periodicSelectedPressureCoeff N a b q‖ ^ 2) ≤
      Real.sqrt E.card *
        (9 * Real.sqrt (∑ n ∈ N, ‖a n‖ ^ 2) * Real.sqrt (∑ n ∈ K, ‖b n‖ ^ 2)) := by
  let A := 9 * Real.sqrt (∑ n ∈ N, ‖a n‖ ^ 2) * Real.sqrt (∑ n ∈ K, ‖b n‖ ^ 2)
  have hA : 0 ≤ A := by positivity
  calc
    _ ≤ Real.sqrt (∑ _q ∈ E, A ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun q _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_periodicSelectedPressureCoeff_le N K a b hb q) 2
    _ = Real.sqrt E.card * A := by
      rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hA]

set_option maxHeartbeats 2100000 in
/-- The finite selected pressure shell is bounded by its own Fourier
    energy and the chart norm of the cutoff derivative test. -/
theorem norm_affineSelectedPressurePairing_le
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (E N : Finset WaveVector) (a b : WaveVector → ComplexVelocity) :
    ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F q)‖ ≤
      (scale⁻¹ * Real.sqrt scale) *
        Real.sqrt (∑ q ∈ E, ‖periodicSelectedPressureCoeff N a b q‖ ^ 2) *
        Real.sqrt (∫ y, ‖F y‖ ^ 2) := by
  let P (q : WaveVector) := periodicSelectedPressureCoeff N a b q
  let G (q : WaveVector) := affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F q
  have hbound : (∑ q ∈ E, ‖G q‖ ^ 2) ≤ scale ^ 3 * ∫ y, ‖F y‖ ^ 2 :=
    sum_sq_affineScalarFourierTest_le hscale e hdet center corner hF hsupport E
  have hp : ‖∑ q ∈ E, P q * G q‖ ≤
      Real.sqrt (∑ q ∈ E, ‖P q‖ ^ 2) * Real.sqrt (∑ q ∈ E, ‖G q‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt E (fun q => ‖P q‖) (fun q => ‖G q‖)
  have hsqrt : Real.sqrt (scale ^ 3) = scale * Real.sqrt scale := by
    rw [show scale ^ 3 = scale ^ 2 * scale by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hscale.le]
  have hpower : scale⁻¹ ^ 2 * (scale * Real.sqrt scale) = scale⁻¹ * Real.sqrt scale := by
    rw [← mul_assoc, pow_two, mul_assoc scale⁻¹ scale⁻¹ scale, inv_mul_cancel₀ hscale.ne', mul_one]
  change ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, P q * G q)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ scale⁻¹ ^ 2 *
        (Real.sqrt (∑ q ∈ E, ‖P q‖ ^ 2) * Real.sqrt (scale ^ 3 * ∫ y, ‖F y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound)
        (Real.sqrt_nonneg _))) (sq_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (pow_nonneg hscale.le _), hsqrt]
      calc
        _ = (scale⁻¹ ^ 2 * (scale * Real.sqrt scale)) *
            Real.sqrt (∑ q ∈ E, ‖P q‖ ^ 2) * Real.sqrt (∫ y, ‖F y‖ ^ 2) := by ring
        _ = _ := by rw [hpower]

set_option maxHeartbeats 2200000 in
/-- The selected pressure work is bounded by the cutoff derivative norm
    and the energy of the same retained inputs. -/
theorem norm_affineSelectedPressurePairing_cutoffDerivative_le
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hsupport : tsupport χ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {Ψ : Space → Space} (hΨ : Continuous Ψ)
    (E N K : Finset WaveVector) (a b : WaveVector → ComplexVelocity)
    (hb : ∀ n ∉ K, b n = 0) :
    ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
          (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q)‖ ≤
      (scale⁻¹ * Real.sqrt scale) *
        (Real.sqrt E.card *
          (9 * Real.sqrt (∑ n ∈ N, ‖a n‖ ^ 2) * Real.sqrt (∑ n ∈ K, ‖b n‖ ^ 2))) *
        Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2) := by
  let F (y : Space) : ℂ := fderiv ℝ χ y (Ψ y)
  have hF : Continuous F :=
    Complex.continuous_ofReal.comp ((hχ.continuous_fderiv one_ne_zero).clm_apply hΨ)
  have hFsupport : tsupport F ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro y hy
    by_contra hnot
    have hz : fderiv ℝ χ y = 0 := fderiv_of_notMem_tsupport ℝ hnot
    exact hy (by simp [F, hz])
  have hpressure := norm_affineSelectedPressurePairing_le hscale e hdet center corner
    hF (hFsupport.trans hsupport) E N a b
  have hFNorm (y : Space) : ‖F y‖ = |fderiv ℝ χ y (Ψ y)| := by
    simp only [F, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hFNorm] at hpressure
  exact hpressure.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_sum_sq_norm_periodicSelectedPressureCoeff_le E N K a b hb)
      (by positivity)) (Real.sqrt_nonneg _))

private theorem sqrt_sum_sq_norm_le_of_input_floor
    {M : ℝ} (hM : 0 < M) (D U : Finset WaveVector) (hDU : D ⊆ U)
    (c : WaveVector → ComplexVelocity) (hD : ∀ n ∈ D, M ≤ frequencyMagnitude n) :
    Real.sqrt (∑ n ∈ D, ‖c n‖ ^ 2) ≤
      M⁻¹ * Real.sqrt (∑ n ∈ U, (frequencyMagnitude n * ‖c n‖) ^ 2) := by
  have hweights : (∑ n ∈ D, (M * ‖c n‖) ^ 2) ≤
      ∑ n ∈ U, (frequencyMagnitude n * ‖c n‖) ^ 2 :=
    (Finset.sum_le_sum fun n hn =>
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hD n hn) (norm_nonneg _)) 2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hDU fun _ _ _ => sq_nonneg _)
  conv_lhs at hweights => simp only [mul_pow, ← Finset.mul_sum]
  have hs := Real.sqrt_le_sqrt hweights
  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le] at hs
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hM).mpr (by simpa only [mul_comm] using hs)

set_option maxHeartbeats 3000000 in
/-- The pressure correction from two inputs above the floor pays with the
    same finite Fourier dissipation that controls their retained source. -/
theorem norm_affineSelectedPressurePairing_cutoffDerivative_le_gradientBudget
    {scale M : ℝ} (hscale : 0 < scale) (hM : 0 < M) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hsupport : tsupport χ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {Ψ : Space → Space} (hΨ : Continuous Ψ)
    (E N K U : Finset WaveVector) (c : WaveVector → ComplexVelocity)
    (hNU : N ⊆ U) (hKU : K ⊆ U)
    (hN : ∀ n ∈ N, M ≤ frequencyMagnitude n) (hK : ∀ n ∈ K, M ≤ frequencyMagnitude n) :
    let a (n : WaveVector) := if n ∈ N then c n else 0
    let b (n : WaveVector) := if n ∈ K then c n else 0
    ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
          (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q)‖ ≤
      (9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt E.card * M⁻¹ ^ 2 *
        Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2)) *
        (∑ n ∈ U, (frequencyMagnitude n * ‖c n‖) ^ 2) := by
  classical
  intro a b
  let D := ∑ n ∈ U, (frequencyMagnitude n * ‖c n‖) ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg fun n _ => sq_nonneg _
  have ha : (∑ n ∈ N, ‖a n‖ ^ 2) = ∑ n ∈ N, ‖c n‖ ^ 2 :=
    Finset.sum_congr rfl fun n hn => by simp [a, hn]
  have hb : (∑ n ∈ K, ‖b n‖ ^ 2) = ∑ n ∈ K, ‖c n‖ ^ 2 :=
    Finset.sum_congr rfl fun n hn => by simp [b, hn]
  have hwork := norm_affineSelectedPressurePairing_cutoffDerivative_le
    hscale e hdet center corner hχ hsupport hΨ E N K a b (fun n hn => if_neg hn)
  rw [ha, hb] at hwork
  refine hwork.trans ?_
  calc
    _ ≤ (scale⁻¹ * Real.sqrt scale) * (Real.sqrt E.card * (9 *
        (M⁻¹ * Real.sqrt D) * (M⁻¹ * Real.sqrt D))) *
          Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2) := by
      gcongr
      · exact sqrt_sum_sq_norm_le_of_input_floor hM N U hNU c hN
      · exact sqrt_sum_sq_norm_le_of_input_floor hM K U hKU c hK
    _ = _ := by
      change _ = _ * D
      calc
        _ = (9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt E.card * M⁻¹ ^ 2 *
            Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2)) * (Real.sqrt D) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hD]

/-- The retained finite gradient budget is paid by the physical
    gradient energy of the same smooth periodic slice. -/
theorem sum_sq_weighted_velocityFourierCoeff_le_cellGradient
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) (cell : Space) (U : Finset WaveVector) :
    (∑ n ∈ U, (frequencyMagnitude n * ‖velocityFourierCoeff u n‖) ^ 2) ≤
      cellIntegral cell (gradientSquared u) := by
  let c := velocityFourierCoeff u
  have hgrad := gradientAmplitude_hasSum_sq hu.1 hu.2.1 cell
  have hmode (n : WaveVector) :
      (frequencyMagnitude n * ‖c n‖) ^ 2 ≤ ∑ i : Fin 3, ‖gradientAmplitude u (n, i)‖ ^ 2 := by
    let x : ComplexVelocity := (frequencyMagnitude n : ℂ) • c n
    let A := ∑ i : Fin 3, ‖x i‖ ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hx : ‖x‖ ≤ Real.sqrt A := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg A)).mpr fun i =>
      (Real.le_sqrt (norm_nonneg _) hA).mpr
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i))
    have hn : ‖x‖ = frequencyMagnitude n * ‖c n‖ := by
      simp only [x, norm_smul, Complex.norm_real, Real.norm_of_nonneg (frequencyMagnitude_nonneg n)]
    rw [hn] at hx
    exact (Real.le_sqrt (mul_nonneg (frequencyMagnitude_nonneg n) (norm_nonneg _)) hA).mp hx
  calc
    _ ≤ ∑ n ∈ U, ∑ i : Fin 3, ‖gradientAmplitude u (n, i)‖ ^ 2 :=
      Finset.sum_le_sum fun n _ => hmode n
    _ = ∑ z ∈ U.product (Finset.univ : Finset (Fin 3)), ‖gradientAmplitude u z‖ ^ 2 :=
      (Finset.sum_product _ _ (fun z => ‖gradientAmplitude u z‖ ^ 2)).symm
    _ ≤ _ := (hgrad.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq hgrad.tsum_eq

set_option maxHeartbeats 2500000 in
/-- The exact selected cutoff pressure correction on a regular solution
    slice is bounded by its physical gradient energy. -/
theorem SolvesOn.norm_affineSelectedPressurePairing_cutoffDerivative_le_cellGradient
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {scale M : ℝ} (hscale : 0 < scale) (hM : 0 < M) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner cell : Space) {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hsupport : tsupport χ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {Ψ : Space → Space} (hΨ : Continuous Ψ) (E N K : Finset WaveVector)
    (hN : ∀ n ∈ N, M ≤ frequencyMagnitude n) (hK : ∀ n ∈ K, M ≤ frequencyMagnitude n) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let a (n : WaveVector) := if n ∈ N then c n else 0
    let b (n : WaveVector) := if n ∈ K then c n else 0
    ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
          (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q)‖ ≤
      (9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt E.card * M⁻¹ ^ 2 *
        Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2)) *
        cellIntegral cell (gradientSquared (fun x => u (x, t))) := by
  classical
  have hbound := norm_affineSelectedPressurePairing_cutoffDerivative_le_gradientBudget
    hscale hM e hdet center corner hχ hsupport hΨ E N K (N ∪ K)
    (velocityFourierCoeff (fun x => u (x, t))) Finset.subset_union_left Finset.subset_union_right hN hK
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (sum_sq_weighted_velocityFourierCoeff_le_cellGradient (hu.smoothPeriodicSolenoidal_slice ht) cell (N ∪ K))
    (by positivity))

end NavierStokes
