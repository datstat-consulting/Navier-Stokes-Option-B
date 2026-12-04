import AnnularRecurrentRegistry
import FourierSynthesis
import FourierRecovery

/-!
# Affine expansion of the recurrent low frequencies

The real Fourier polynomial below the hull floor has a trace-free linear
part. Finite lattice counts and the physical energy inequality control its
strain and its quadratic Taylor remainder on a recurrent packet core.
-/

open Filter Set
open scoped ContDiff NNReal Topology

namespace NavierStokes

private theorem norm_modePhase_le_frequency (k : WaveVector) : ‖modePhase k‖ ≤ 3 * frequencyMagnitude k := by
  have hSize : waveSize k ≤ 3 * Real.sqrt (waveLengthSq k) := by
    calc
      _ ≤ ∑ _ : Fin 3, Real.sqrt (waveLengthSq k) := Finset.sum_le_sum fun i _ => wave_coordinate_le k i
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (2 * Real.pi) * waveSize k := norm_modePhase_le k
    _ ≤ (2 * Real.pi) * (3 * Real.sqrt (waveLengthSq k)) := mul_le_mul_of_nonneg_left hSize (by positivity)
    _ = _ := by unfold frequencyMagnitude; ring

private theorem fderiv_scalarPolynomial_eq (S : Finset WaveVector) (c : WaveVector → ℂ) (x : Space) :
    fderiv ℝ (scalarPolynomial S c) x = ∑ k ∈ S, (c k * modeCharacter k x) • modePhase k := by
  have h (k : WaveVector) : HasFDerivAt (fun y => c k * modeCharacter k y)
      ((c k * modeCharacter k x) • modePhase k) x := by
    have hm := (hasFDerivAt_modeCharacter k x).const_mul (c k)
    convert hm using 1
    exact ContinuousLinearMap.ext fun y => mul_assoc _ _ _
  exact (HasFDerivAt.fun_sum fun k _ => h k).fderiv

private theorem norm_modeCharacter_sub_le (k : WaveVector) (x y : Space) :
    ‖modeCharacter k y - modeCharacter k x‖ ≤ ‖modePhase k‖ * ‖y - x‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun z _ => (hasFDerivAt_modeCharacter k z).differentiableAt)
    _ (convex_univ : Convex ℝ (univ : Set Space)) (mem_univ x) (mem_univ y)
  intro z _
  rw [(hasFDerivAt_modeCharacter k z).fderiv, norm_smul, norm_modeCharacter, one_mul]

private theorem norm_fderiv_scalarPolynomial_le (S : Finset WaveVector) (c : WaveVector → ℂ)
    {M : ℝ} (hS : ∀ k ∈ S, frequencyMagnitude k ≤ M) (x : Space) :
    ‖fderiv ℝ (scalarPolynomial S c) x‖ ≤ 3 * M * ∑ k ∈ S, ‖c k‖ := by
  rw [fderiv_scalarPolynomial_eq]
  calc
    _ ≤ ∑ k ∈ S, ‖(c k * modeCharacter k x) • modePhase k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, (3 * M) * ‖c k‖ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_smul, norm_mul, norm_modeCharacter, mul_one, mul_comm (3 * M)]
      exact mul_le_mul_of_nonneg_left ((norm_modePhase_le_frequency k).trans
        (mul_le_mul_of_nonneg_left (hS k hk) (by norm_num))) (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem norm_fderiv_scalarPolynomial_sub_le (S : Finset WaveVector) (c : WaveVector → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ M) (x y : Space) :
    ‖fderiv ℝ (scalarPolynomial S c) y - fderiv ℝ (scalarPolynomial S c) x‖ ≤
      ((3 * M) ^ 2 * ∑ k ∈ S, ‖c k‖) * ‖y - x‖ := by
  rw [fderiv_scalarPolynomial_eq, fderiv_scalarPolynomial_eq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ S, ‖(c k * modeCharacter k y) • modePhase k - (c k * modeCharacter k x) • modePhase k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ S, ((3 * M) ^ 2 * ‖c k‖) * ‖y - x‖ := by
      apply Finset.sum_le_sum
      intro k hk
      have hphase := (norm_modePhase_le_frequency k).trans
        (mul_le_mul_of_nonneg_left (hS k hk) (by norm_num))
      rw [← sub_smul (c k * modeCharacter k y) (c k * modeCharacter k x) (modePhase k),
        ← mul_sub, norm_smul, norm_mul]
      calc
        _ ≤ ‖c k‖ * ((3 * M) * ‖y - x‖) * (3 * M) := by
          gcongr
          exact (norm_modeCharacter_sub_le k x y).trans (mul_le_mul_of_nonneg_right hphase (norm_nonneg _))
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- The affine Taylor remainder is controlled by the squared band edge and
    the finite Fourier mass. This estimate holds on the covering space. -/
theorem norm_scalarPolynomial_affine_remainder_le (S : Finset WaveVector) (c : WaveVector → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ M) (x y : Space) :
    ‖scalarPolynomial S c y - scalarPolynomial S c x - fderiv ℝ (scalarPolynomial S c) x (y - x)‖ ≤
      ((3 * M) ^ 2 * ∑ k ∈ S, ‖c k‖) * ‖y - x‖ ^ 2 := by
  let f := scalarPolynomial S c
  let D := fderiv ℝ f x
  let g (z : Space) := f z - f x - D (z - x)
  let R := ‖y - x‖
  let B := (3 * M) ^ 2 * ∑ k ∈ S, ‖c k‖
  have hD (z : Space) : HasFDerivAt g (fderiv ℝ f z - D) z :=
    (((smooth_scalarPolynomial S c).differentiable (by simp) z).hasFDerivAt.sub_const (f x)).sub
      (D.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x))
  have hbound (z : Space) (hz : z ∈ Metric.closedBall x R) : ‖fderiv ℝ g z‖ ≤ B * R := by
    rw [(hD z).fderiv]
    exact (norm_fderiv_scalarPolynomial_sub_le S c hM hS x z).trans
      (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz) (by positivity))
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall x R)
    (fun z _ => (hD z).differentiableAt) hbound (convex_closedBall x R)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [R, dist_eq_norm] : y ∈ Metric.closedBall x R)
  have hx : g x = 0 := by simp [g]
  rw [hx, sub_zero] at hb
  exact hb.trans_eq (by dsimp only [B, R]; ring)

/-- The low-frequency velocity on the covering space. The mean mode is
    separated from this polynomial. -/
noncomputable def periodicLowFrequencyVelocity (M : ℝ) (w : Space → Space) (x : Space) : Space :=
  fun j => (scalarPolynomial (annularCutoffModes M) (fun k => velocityFourierCoeff w k j) x).re

/-- The real low-frequency polynomial retains the velocity coefficients on
    its annulus. -/
theorem velocityFourierCoeff_periodicLowFrequencyVelocity {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (M : ℝ) (k : WaveVector) :
    velocityFourierCoeff (periodicLowFrequencyVelocity M w) k =
      if k ∈ annularCutoffModes M then velocityFourierCoeff w k else 0 := by
  classical
  let S := annularCutoffModes M
  let c (j : WaveVector) := if j ∈ S then velocityFourierCoeff w j else 0
  have hc : Summable (fun j => ‖c j‖) := summable_of_ne_finset_zero (s := S) fun j hj => by simp [c, hj]
  have hreal (j : WaveVector) : c (-j) = conjugateVelocity (c j) := by
    have hneg : -j ∈ S ↔ j ∈ S := by simp [S, mem_annularCutoffModes, frequencyMagnitude_neg]
    by_cases hj : j ∈ S
    · simpa only [c, if_pos hj, if_pos (hneg.mpr hj)] using velocityFourierCoeff_hermitian hw j
    · have hnj : -j ∉ S := fun h => hj (hneg.mp h)
      simp [c, hj, hnj]
  have heq : (fun x i => (velocityFourierSeries c x i).re) = periodicLowFrequencyVelocity M w := by
    funext x i
    change (∑' j, c j i * modeCharacter j x).re = (scalarPolynomial S (fun j => velocityFourierCoeff w j i) x).re
    rw [tsum_eq_sum (s := S) (fun j hj => by simp [c, hj]), scalarPolynomial]
    exact congrArg Complex.re (Finset.sum_congr rfl fun j hj => by simp only [c, if_pos hj])
  rw [← heq]
  exact velocityFourierCoeff_real_synthesis hc hreal k

theorem smooth_periodicLowFrequencyVelocity (M : ℝ) (w : Space → Space) :
    ContDiff ℝ ∞ (periodicLowFrequencyVelocity M w) := by
  apply contDiff_pi.mpr
  intro j
  exact Complex.reCLM.contDiff.comp
    (smooth_scalarPolynomial (annularCutoffModes M) (fun k => velocityFourierCoeff w k j))

private theorem fderiv_periodicLowFrequencyVelocity_apply (M : ℝ) (w : Space → Space) (x y : Space) (j : Fin 3) :
    fderiv ℝ (periodicLowFrequencyVelocity M w) x y j =
      (fderiv ℝ (scalarPolynomial (annularCutoffModes M) (fun k => velocityFourierCoeff w k j)) x y).re := by
  let p (i : Fin 3) := scalarPolynomial (annularCutoffModes M) (fun k => velocityFourierCoeff w k i)
  have h (i : Fin 3) : HasFDerivAt (fun z => (p i z).re) (Complex.reCLM.comp (fderiv ℝ (p i) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x (((smooth_scalarPolynomial _ _).differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (fun z i => (p i z).re) x y j = _
  rw [fderiv_pi (fun i => (h i).differentiableAt)]
  change fderiv ℝ (fun z => (p j z).re) x y = _
  rw [(h j).fderiv]
  rfl

/-- Only the intervening Fourier modes contribute to the difference of
    the two low-frequency velocity gradients. -/
theorem norm_fderiv_periodicLowFrequencyVelocity_cutoff_sub_le {M U : ℝ} (hMU : M ≤ U) (hU : 0 ≤ U)
    (w : Space → Space) (x : Space) :
    ‖fderiv ℝ (periodicLowFrequencyVelocity U w) x - fderiv ℝ (periodicLowFrequencyVelocity M w) x‖ ≤
      3 * U * ∑ k ∈ annularCutoffModes U \ annularCutoffModes M, ‖velocityFourierCoeff w k‖ := by
  classical
  let Q := annularCutoffModes U \ annularCutoffModes M
  have hsub : annularCutoffModes M ⊆ annularCutoffModes U := fun k hk =>
    mem_annularCutoffModes.mpr ⟨(mem_annularCutoffModes.mp hk).1, (mem_annularCutoffModes.mp hk).2.trans hMU⟩
  have hQ (k : WaveVector) (hk : k ∈ Q) : frequencyMagnitude k ≤ U :=
    (mem_annularCutoffModes.mp (Finset.mem_sdiff.mp hk).1).2
  have hd (i : Fin 3) :
      fderiv ℝ (scalarPolynomial (annularCutoffModes U) (fun k => velocityFourierCoeff w k i)) x -
        fderiv ℝ (scalarPolynomial (annularCutoffModes M) (fun k => velocityFourierCoeff w k i)) x =
        fderiv ℝ (scalarPolynomial Q (fun k => velocityFourierCoeff w k i)) x := by
    simp only [fderiv_scalarPolynomial_eq]
    rw [← Finset.sum_sdiff hsub]
    change _ + _ - _ = _
    abel
  have hnorm (i : Fin 3) :
      ‖fderiv ℝ (scalarPolynomial Q (fun k => velocityFourierCoeff w k i)) x‖ ≤
        3 * U * ∑ k ∈ Q, ‖velocityFourierCoeff w k‖ :=
    (norm_fderiv_scalarPolynomial_le Q _ hQ x).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => norm_le_pi_norm (velocityFourierCoeff w k) i) (by positivity))
  have hB : 0 ≤ 3 * U * ∑ k ∈ Q, ‖velocityFourierCoeff w k‖ := (norm_nonneg _).trans (hnorm 0)
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro y
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg _))).mpr
  intro i
  rw [ContinuousLinearMap.sub_apply, Pi.sub_apply, fderiv_periodicLowFrequencyVelocity_apply,
    fderiv_periodicLowFrequencyVelocity_apply, ← Complex.sub_re, ← ContinuousLinearMap.sub_apply,
    hd, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hnorm i) (norm_nonneg _)))

private theorem norm_fderiv_periodicLowFrequencyVelocity_sub_le {M : ℝ} (hM : 0 ≤ M)
    (w : Space → Space) (x y : Space) :
    ‖fderiv ℝ (periodicLowFrequencyVelocity M w) y - fderiv ℝ (periodicLowFrequencyVelocity M w) x‖ ≤
      ((3 * M) ^ 2 * ∑ k ∈ annularCutoffModes M, ‖velocityFourierCoeff w k‖) * ‖y - x‖ := by
  let S := annularCutoffModes M
  let B := (3 * M) ^ 2 * ∑ k ∈ S, ‖velocityFourierCoeff w k‖
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (norm_nonneg _))
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hB (norm_nonneg _)) (norm_nonneg _))).mpr
  intro j
  let c (k : WaveVector) := velocityFourierCoeff w k j
  let f := scalarPolynomial S c
  change |fderiv ℝ (periodicLowFrequencyVelocity M w) y v j -
    fderiv ℝ (periodicLowFrequencyVelocity M w) x v j| ≤ B * ‖y - x‖ * ‖v‖
  rw [fderiv_periodicLowFrequencyVelocity_apply, fderiv_periodicLowFrequencyVelocity_apply,
    ← Complex.sub_re, ← ContinuousLinearMap.sub_apply]
  have hmass : (∑ k ∈ S, ‖c k‖) ≤ ∑ k ∈ S, ‖velocityFourierCoeff w k‖ :=
    Finset.sum_le_sum fun k _ => norm_le_pi_norm (velocityFourierCoeff w k) j
  have hD := norm_fderiv_scalarPolynomial_sub_le S c hM
    (fun k hk => (mem_annularCutoffModes.mp hk).2) x y
  exact (Complex.abs_re_le_norm _).trans (((fderiv ℝ f y - fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hD.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass (sq_nonneg _)) (norm_nonneg _))) (norm_nonneg _)))

set_option maxHeartbeats 700000 in
/-- The square of the low-band strain is bounded by the actual velocity
    gradient energy. The lattice count enters through Cauchy–Schwarz. -/
theorem norm_sq_fderiv_periodicLowFrequencyVelocity_le_gradient {w : Space → Space}
    (hw : ContDiff ℝ ∞ w) (hper : PeriodicField w) (M : ℝ) (a x : Space) :
    ‖fderiv ℝ (periodicLowFrequencyVelocity M w) x‖ ^ 2 ≤
      9 * ((annularCutoffModes M).card : ℝ) * cellIntegral a (gradientSquared w) := by
  let S := annularCutoffModes M
  let c := velocityFourierCoeff w
  let B := ∑ k ∈ S, frequencyMagnitude k * ‖c k‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ => mul_nonneg (frequencyMagnitude_nonneg k) (norm_nonneg _)
  have hD (j : Fin 3) : ‖fderiv ℝ (scalarPolynomial S (fun k => c k j)) x‖ ≤ 3 * B := by
    rw [fderiv_scalarPolynomial_eq, Finset.mul_sum]
    calc
      _ ≤ ∑ k ∈ S, ‖(c k j * modeCharacter k x) • modePhase k‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul, norm_mul, norm_modeCharacter, mul_one]
        exact (mul_le_mul (norm_le_pi_norm (c k) j) (norm_modePhase_le_frequency k)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have hstrain : ‖fderiv ℝ (periodicLowFrequencyVelocity M w) x‖ ≤ 3 * B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    rw [fderiv_periodicLowFrequencyVelocity_apply, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (((fderiv ℝ (scalarPolynomial S (fun k => c k j)) x).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hD j) (norm_nonneg _)))
  have hsum := frequency_sq_mul_velocityModeEnergy_hasSum hw hper a
  have hCauchy : B ^ 2 ≤ (S.card : ℝ) * cellIntegral a (gradientSquared w) := by
    calc
      _ ≤ (S.card : ℝ) * ∑ k ∈ S, (frequencyMagnitude k * ‖c k‖) ^ 2 := by
        simpa [B, mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq S
          (fun k => frequencyMagnitude k * ‖c k‖) (fun _ => (1 : ℝ))
      _ ≤ (S.card : ℝ) * ∑ k ∈ S, frequencyMagnitude k ^ 2 * velocityModeEnergy w k := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum fun k _ => by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (norm_velocityFourierCoeff_sq_le_modeEnergy w k) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((hsum.summable.sum_le_tsum S (fun k _ => mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg w k))).trans_eq
          hsum.tsum_eq) (Nat.cast_nonneg _)
  calc
    _ ≤ (3 * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstrain 2
    _ = 9 * B ^ 2 := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCauchy (by norm_num)

theorem SolvesOn.periodicLowFrequencyVelocity_divergence_zero {T ν t M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (x : Space) : spatialDivergence (periodicLowFrequencyVelocity M (fun y => u (y, t))) x = 0 := by
  let w (y : Space) := u (y, t)
  let S := annularCutoffModes M
  let c := velocityFourierCoeff w
  let b : ModeState S := fun k => c k.1
  have hfield (i : Fin 3) : (fun y => velocityPolynomial S b y i) = scalarPolynomial S (fun k => c k i) := by
    funext y
    apply Finset.sum_congr rfl
    intro k hk
    simp [modeValue_of_mem b hk, b]
  have hdiv := velocityPolynomial_solenoidal (S := S) (a := b)
    (fun k => velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ht) k.1) x
  simp_rw [hfield] at hdiv
  unfold spatialDivergence coordinateDerivative periodicLowFrequencyVelocity
  have hterm (i : Fin 3) :
      fderiv ℝ (fun y => (scalarPolynomial S (fun k => c k i) y).re) x (basis i) =
        (complexSpatialDerivative i (scalarPolynomial S (fun k => c k i)) x).re := by
    let f := scalarPolynomial S (fun k => c k i)
    have h : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
      Complex.reCLM.hasFDerivAt.comp x ((smooth_scalarPolynomial S (fun k => c k i)).differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (fun y => (f y).re) x (basis i) = _
    rw [h.fderiv]
    rfl
  change (∑ i : Fin 3, fderiv ℝ (fun y => (scalarPolynomial S (fun k => c k i) y).re) x (basis i)) = 0
  simp_rw [hterm, ← Complex.re_sum, hdiv, Complex.zero_re]

theorem annularCutoffModes_card_le {M : ℝ} (hM : 1 ≤ M) :
    ((annularCutoffModes M).card : ℝ) ≤ (5 * M) ^ 3 := by
  have hcard := Finset.card_filter_le (s := waveBox ⌈M⌉₊)
    (p := fun n => n ≠ 0 ∧ frequencyMagnitude n ≤ M)
  have hc : ((annularCutoffModes M).card : ℝ) ≤ ((waveBox ⌈M⌉₊).card : ℝ) := by exact_mod_cast hcard
  refine hc.trans ?_
  rw [waveBox_card_eq]
  push_cast
  have hceil := (Nat.ceil_lt_add_one (zero_le_one.trans hM)).le
  exact pow_le_pow_left₀ (by positivity) (by linarith) 3

private theorem SolvesOn.annularCutoffFourierMass_le {T ν t M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T) (hM : 1 ≤ M) :
    (∑ k ∈ annularCutoffModes M, ‖velocityFourierCoeff (fun y => u (y, t)) k‖) ≤
      ((5 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (cellEnergy 0 u₀)) * M ^ (3 / 2 : ℝ) := by
  let w (y : Space) := u (y, t)
  let S := annularCutoffModes M
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hsum := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 0
  have hE : (∑ k ∈ S, velocityModeEnergy w k) ≤ cellEnergy 0 u₀ :=
    (hsum.summable.sum_le_tsum S (fun k _ => velocityModeEnergy_nonneg w k)).trans
      (hsum.tsum_eq.trans_le (cellEnergy_le_initial hu hν ht 0))
  have hmass := (fourierMass_finset_sq_le_card_mul_modeEnergy w S).trans
    (mul_le_mul (annularCutoffModes_card_le hM) hE (Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg w k)
      (by positivity))
  calc
    _ ≤ Real.sqrt ((5 * M) ^ 3 * cellEnergy 0 u₀) := Real.le_sqrt_of_sq_le hmass
    _ = _ := by
      have hsqrt : Real.sqrt ((5 * M) ^ 3) = (5 * M) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 5 * M)]
        norm_num
      rw [Real.sqrt_mul (pow_nonneg (by positivity : 0 ≤ 5 * M) 3), hsqrt,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (zero_le_one.trans hM)]
      ring

/-- The spatial Hessian of the periodic low-frequency velocity is bounded
    at every regular time by the initial energy and the cutoff to the
    power (7/2). -/
theorem SolvesOn.exists_periodicLowFrequencyVelocity_hessian_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ M ≥ 1, ∀ x : Space,
      let U := periodicLowFrequencyVelocity M (fun y => u (y, t))
      ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ C * M ^ (7 / 2 : ℝ) := by
  let C₀ := (5 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (cellEnergy 0 u₀)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨9 * C₀, mul_nonneg (by norm_num) hC₀, ?_⟩
  intro t ht M hM x U
  let w := fun y => u (y, t)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  let L : ℝ≥0 := ⟨9 * C₀ * M ^ (7 / 2 : ℝ), by positivity⟩
  have hL : LipschitzWith L (fderiv ℝ U) := by
    apply LipschitzWith.of_dist_le_mul
    intro z y
    rw [dist_eq_norm, dist_eq_norm]
    calc
      _ ≤ ((3 * M) ^ 2 * ∑ k ∈ annularCutoffModes M, ‖velocityFourierCoeff w k‖) * ‖z - y‖ :=
        norm_fderiv_periodicLowFrequencyVelocity_sub_le hM₀.le w y z
      _ ≤ ((3 * M) ^ 2 * (C₀ * M ^ (3 / 2 : ℝ))) * ‖z - y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hu.annularCutoffFourierMass_le hν ht hM) (sq_nonneg _)) (norm_nonneg _)
      _ = _ := by
        change _ = 9 * C₀ * M ^ (7 / 2 : ℝ) * ‖z - y‖
        rw [show (7 / 2 : ℝ) = 2 + 3 / 2 by norm_num, Real.rpow_add hM₀, Real.rpow_two]
        ring
  exact norm_fderiv_le_of_lipschitz ℝ hL

/-- The low velocity and its spatial derivative are continuous in time at
    each fixed point of the covering space. -/
theorem SolvesOn.continuousOn_periodicLowFrequencyVelocity_and_fderiv {T ν s M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hs : s < T) (x : Space) :
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun y => u (y, t))
    ContinuousOn (fun t => U t x) (Icc 0 s) ∧
      ContinuousOn (fun t => fderiv ℝ (U t) x) (Icc 0 s) := by
  intro U
  let S := annularCutoffModes M
  let c (t : ℝ) := velocityFourierCoeff (fun y => u (y, t))
  have hc (k : WaveVector) (j : Fin 3) : ContinuousOn (fun t => c t k j) (Icc 0 s) :=
    (continuous_apply j).comp_continuousOn (hu.continuousOn_velocityFourierCoeff hs k)
  refine ⟨continuousOn_pi.mpr (fun j => ?_), ?_⟩
  · exact Complex.continuous_re.comp_continuousOn (continuousOn_finset_sum S fun k _ =>
      (hc k j).mul continuousOn_const)
  · have hcol (i : Fin 3) : ContinuousOn (fun t => fderiv ℝ (U t) x (basis i)) (Icc 0 s) := by
      apply continuousOn_pi.mpr
      intro j
      have he (t : ℝ) : fderiv ℝ (U t) x (basis i) j =
          (∑ k ∈ S, (c t k j * modeCharacter k x) * modePhase k (basis i)).re := by
        rw [fderiv_periodicLowFrequencyVelocity_apply, fderiv_scalarPolynomial_eq]
        simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, S, c]
      simp_rw [he]
      exact Complex.continuous_re.comp_continuousOn (continuousOn_finset_sum S fun k _ =>
        ((hc k j).mul continuousOn_const).mul continuousOn_const)
    let L (i : Fin 3) := ContinuousLinearMap.smulRightL ℝ Space Space (ContinuousLinearMap.proj i)
    have hsum (t : ℝ) : fderiv ℝ (U t) x = ∑ i : Fin 3, L i (fderiv ℝ (U t) x (basis i)) := by
      ext y : 1
      have hy : (∑ i : Fin 3, y i • basis i) = y := by
        ext j
        simp [basis, Finset.sum_apply, Pi.single_apply]
      change fderiv ℝ (U t) x y = (∑ i : Fin 3, L i (fderiv ℝ (U t) x (basis i))) y
      simp only [ContinuousLinearMap.sum_apply, L, ContinuousLinearMap.smulRightL_apply_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, ← map_smul, ← map_sum, hy]
    rw [show (fun t => fderiv ℝ (U t) x) = fun t => ∑ i : Fin 3, L i (fderiv ℝ (U t) x (basis i)) from
      funext hsum]
    exact continuousOn_finset_sum Finset.univ fun i _ => (L i).continuous.comp_continuousOn (hcol i)

set_option maxHeartbeats 700000 in
/-- The low vector field and its spatial derivative have uniform bounds
    and uniform spatial Lipschitz constants on the regular interval. -/
theorem SolvesOn.exists_periodicLowFrequencyVelocity_lipschitz_bounds {T ν M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) :
    ∃ B ≥ (1 : ℝ), ∀ t ∈ Ico 0 T,
      let U := periodicLowFrequencyVelocity M (fun y => u (y, t))
      ∀ x y : Space, ‖U x‖ ≤ B ∧ ‖fderiv ℝ U x‖ ≤ B ∧
        ‖U y - U x‖ ≤ B * ‖y - x‖ ∧ ‖fderiv ℝ U y - fderiv ℝ U x‖ ≤ B * ‖y - x‖ := by
  let D := ((5 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (cellEnergy 0 u₀)) * M ^ (3 / 2 : ℝ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let B := 1 + ((1 + 3 * M + (3 * M) ^ 2) * D)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hlin : 0 ≤ 3 * M * D := by positivity
  have hquad : 0 ≤ (3 * M) ^ 2 * D := by positivity
  have hDB : D ≤ B := by dsimp only [B]; nlinarith only [hlin, hquad]
  have hB₁ : 3 * M * D ≤ B := by dsimp only [B]; nlinarith only [hD, hquad]
  have hB₂ : (3 * M) ^ 2 * D ≤ B := by dsimp only [B]; nlinarith only [hD, hlin]
  refine ⟨B, hB, ?_⟩
  intro t ht U
  let w (y : Space) := u (y, t)
  let S := annularCutoffModes M
  let c (j : Fin 3) (k : WaveVector) := velocityFourierCoeff w k j
  let p (j : Fin 3) := scalarPolynomial S (c j)
  have hS : ∀ k ∈ S, frequencyMagnitude k ≤ M := fun _ hk => (mem_annularCutoffModes.mp hk).2
  have hmass (j : Fin 3) : ∑ k ∈ S, ‖c j k‖ ≤ D :=
    (Finset.sum_le_sum fun k (_ : k ∈ S) => norm_le_pi_norm (velocityFourierCoeff w k) j).trans
      (hu.annularCutoffFourierMass_le hν ht hM)
  have hcont : ContDiff ℝ 1 U := (smooth_periodicLowFrequencyVelocity M w).of_le (by simp)
  have hValue (x : Space) : ‖U x‖ ≤ B := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)).mpr fun j => by
    change ‖(p j x).re‖ ≤ B
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (by
      simp only [norm_mul, norm_modeCharacter, mul_one]
      exact (hmass j).trans hDB))
  have hDerivative (x : Space) : ‖fderiv ℝ U x‖ ≤ B :=
    ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hB) fun y =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
        rw [fderiv_periodicLowFrequencyVelocity_apply, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (((fderiv ℝ (p j) x).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right ((norm_fderiv_scalarPolynomial_le S (c j) hS x).trans
            ((mul_le_mul_of_nonneg_left (hmass j) (by positivity)).trans hB₁)) (norm_nonneg _)))
  intro x y
  refine ⟨hValue x, hDerivative x, ?_, ?_⟩
  · exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ => hcont.differentiable one_ne_zero z) (fun z _ => hDerivative z) convex_univ trivial trivial
  · exact (norm_fderiv_periodicLowFrequencyVelocity_sub_le hM₀ w x y).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (hu.annularCutoffFourierMass_le hν ht hM) (sq_nonneg _)).trans hB₂) (norm_nonneg _))

/-- The physical energy controls the low-band strain and the quadratic
    affine remainder uniformly over all regular times and centers. -/
theorem SolvesOn.exists_periodicLowFrequencyVelocity_affine_bounds {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ M ≥ 1, ∀ x : Space,
      let U := periodicLowFrequencyVelocity M (fun y => u (y, t))
      let A := fderiv ℝ U x
      ‖A‖ ≤ C * M ^ (5 / 2 : ℝ) ∧
        ∀ y : Space, ‖U y - U x - A (y - x)‖ ≤ C * M ^ (7 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  let C₀ := (5 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (cellEnergy 0 u₀)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨9 * C₀, by positivity, ?_⟩
  intro t ht M hM x U A
  let w (y : Space) := u (y, t)
  let S := annularCutoffModes M
  let p (i : Fin 3) := scalarPolynomial S (fun k => velocityFourierCoeff w k i)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hS (k : WaveVector) (hk : k ∈ S) : frequencyMagnitude k ≤ M := (mem_annularCutoffModes.mp hk).2
  have hmass (i : Fin 3) : ∑ k ∈ S, ‖velocityFourierCoeff w k i‖ ≤ C₀ * M ^ (3 / 2 : ℝ) :=
    (Finset.sum_le_sum fun k (_ : k ∈ S) => norm_le_pi_norm (velocityFourierCoeff w k) i).trans
      (hu.annularCutoffFourierMass_le hν ht hM)
  have hD (i : Fin 3) : ‖fderiv ℝ (p i) x‖ ≤ 9 * C₀ * M ^ (5 / 2 : ℝ) := by
    calc
      _ ≤ 3 * M * (C₀ * M ^ (3 / 2 : ℝ)) :=
        (norm_fderiv_scalarPolynomial_le S _ hS x).trans (mul_le_mul_of_nonneg_left (hmass i) (by positivity))
      _ = 3 * C₀ * M ^ (5 / 2 : ℝ) := by
        rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hM₀, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hR (i : Fin 3) (y : Space) : ‖p i y - p i x - fderiv ℝ (p i) x (y - x)‖ ≤
      9 * C₀ * M ^ (7 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    calc
      _ ≤ ((3 * M) ^ 2 * (C₀ * M ^ (3 / 2 : ℝ))) * ‖y - x‖ ^ 2 :=
        (norm_scalarPolynomial_affine_remainder_le S _ hM₀.le hS x y).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmass i) (sq_nonneg _)) (sq_nonneg _))
      _ = _ := by
        rw [show (7 / 2 : ℝ) = 2 + 3 / 2 by norm_num, Real.rpow_add hM₀, Real.rpow_two]
        ring
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_, fun y => ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖fderiv ℝ (periodicLowFrequencyVelocity M w) x y i‖ ≤ _
    rw [fderiv_periodicLowFrequencyVelocity_apply, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (((fderiv ℝ (p i) x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hD i) (norm_nonneg _)))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖(p i y).re - (p i x).re - fderiv ℝ (periodicLowFrequencyVelocity M w) x (y - x) i‖ ≤ _
    rw [fderiv_periodicLowFrequencyVelocity_apply, Real.norm_eq_abs, ← Complex.sub_re, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hR i y)

set_option maxHeartbeats 1000000 in
/-- A cutoff shared by the affine strip and the high-frequency reset. Above
    one scale threshold, the normalized reset, strain, and core remainder
    are simultaneously small. The threshold precedes the choice of hull. -/
theorem SolvesOn.exists_recurrent_lowFrequency_affine_reset_scale {T ν t₀ θ R ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht₀ : t₀ ∈ Ico 0 T) (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
      let M := scale ^ θ
      scale * highVelocityEnergy (fun y => u (y, t₀)) M ≤ ε ∧
        ∀ t ∈ Ico 0 T, ∀ x : Space,
          let U := periodicLowFrequencyVelocity M (fun y => u (y, t))
          let A := fderiv ℝ U x
          spatialDivergence U x = 0 ∧ ‖A‖ ≤ ε * scale ^ 2 ∧
            ∀ y : Space, ‖y - x‖ ≤ R / scale → ‖U y - U x - A (y - x)‖ ≤ ε * scale := by
  obtain ⟨C, hC, hAffine⟩ := hu.exists_periodicLowFrequencyVelocity_affine_bounds hν
  let w₀ (y : Space) := u (y, t₀)
  let G := cellIntegral 0 (gradientSquared w₀)
  let a := 2 * θ - 1
  let b := 2 - θ * (5 / 2)
  let c := 3 - θ * (7 / 2)
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  have hc : 0 < c := by dsimp only [c]; linarith
  have hsmall {α : ℝ} (hα : 0 < α) (B : ℝ) : ∀ᶠ scale : ℝ in atTop, B * scale ^ (-α) ≤ ε := by
    have hlim : Tendsto (fun scale : ℝ => B * scale ^ (-α)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul B
    exact ((tendsto_order.mp hlim).2 ε hε).mono fun _ h => h.le
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((hsmall ha G).and ((hsmall hb C).and (hsmall hc (C * R ^ 2))))
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro scale hScale M
  have hScale₁ : 1 ≤ scale := (le_max_left _ _).trans hScale
  have hScale₀ : 0 < scale := zero_lt_one.trans_le hScale₁
  have hM : 1 ≤ M := Real.one_le_rpow hScale₁ (by linarith)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨hG, hS, hRemainder⟩ := hL scale ((le_max_right _ _).trans hScale)
  have hpow (d : ℝ) : M ^ d = scale ^ (θ * d) := (Real.rpow_mul hScale₀.le θ d).symm
  refine ⟨?_, ?_⟩
  · have hw := hu.smoothPeriodicSolenoidal_slice ht₀
    have hscale : scale * (M ^ 2)⁻¹ = scale ^ (-a) := by
      rw [← Real.rpow_natCast M 2, hpow, ← Real.rpow_neg hScale₀.le]
      calc
        _ = scale ^ (1 : ℝ) * scale ^ (-(θ * 2)) := by rw [Real.rpow_one]; norm_num
        _ = _ := by rw [← Real.rpow_add hScale₀]; congr 1; dsimp only [a]; ring
    calc
      _ ≤ scale * ((M ^ 2)⁻¹ * G) := mul_le_mul_of_nonneg_left
        (highVelocityEnergy_le_gradient hw.1 hw.2.1 hM₀ 0) hScale₀.le
      _ = G * (scale * (M ^ 2)⁻¹) := by ring
      _ ≤ ε := by rwa [hscale]
  · intro t ht x U A
    obtain ⟨hA, hTaylor⟩ := hAffine t ht M hM x
    refine ⟨hu.periodicLowFrequencyVelocity_divergence_zero ht x, ?_, ?_⟩
    · have hscale : M ^ (5 / 2 : ℝ) = scale ^ (-b) * scale ^ (2 : ℕ) := by
        rw [hpow, ← Real.rpow_natCast scale 2, ← Real.rpow_add hScale₀]
        congr 1
        dsimp only [b]
        ring
      calc
        _ ≤ C * M ^ (5 / 2 : ℝ) := hA
        _ = (C * scale ^ (-b)) * scale ^ 2 := by rw [hscale, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hS (sq_nonneg _)
    · intro y hy
      have hscale : M ^ (7 / 2 : ℝ) = scale ^ (-c) * scale ^ (3 : ℕ) := by
        rw [hpow, ← Real.rpow_natCast scale 3, ← Real.rpow_add hScale₀]
        congr 1
        dsimp only [c]
        ring
      calc
        _ ≤ C * M ^ (7 / 2 : ℝ) * ‖y - x‖ ^ 2 := hTaylor y
        _ ≤ C * M ^ (7 / 2 : ℝ) * (R / scale) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by positivity)
        _ = (C * R ^ 2 * scale ^ (-c)) * scale := by rw [hscale]; field_simp [hScale₀.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hRemainder hScale₀.le

/-- The same late-scale estimates hold at a fixed positive multiple of
    the power-law cutoff, in the original physical scale and core radius. -/
theorem SolvesOn.exists_recurrent_lowFrequency_affine_reset_scale_mul {T ν t₀ θ R ε κ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht₀ : t₀ ∈ Ico 0 T) (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
      let M := κ * scale ^ θ
      scale * highVelocityEnergy (fun y => u (y, t₀)) M ≤ ε ∧
        ∀ t ∈ Ico 0 T, ∀ x : Space,
          let U := periodicLowFrequencyVelocity M (fun y => u (y, t))
          let A := fderiv ℝ U x
          spatialDivergence U x = 0 ∧ ‖A‖ ≤ ε * scale ^ 2 ∧
            ∀ y : Space, ‖y - x‖ ≤ R / scale → ‖U y - U x - A (y - x)‖ ≤ ε * scale := by
  let factor := κ ^ θ⁻¹
  have hθ : 0 < θ := (by norm_num : (0 : ℝ) < 1 / 2).trans hθ₁
  have hf : 0 < factor := Real.rpow_pos_of_pos hκ _
  let budget := min (ε * factor) (min (ε / factor ^ 2) (ε / factor))
  have hbudget : 0 < budget := lt_min (mul_pos hε hf)
    (lt_min (div_pos hε (sq_pos_of_pos hf)) (div_pos hε hf))
  have hpower : factor ^ θ = κ := by
    rw [← Real.rpow_mul hκ.le, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  obtain ⟨Λ, _, haffine⟩ := hu.exists_recurrent_lowFrequency_affine_reset_scale (R := R * factor)
    hν ht₀ hθ₁ hθ₂ hbudget
  refine ⟨max 1 (Λ / factor), le_max_left _ _, ?_⟩
  intro scale hscale M
  have hscale₀ : 0 < scale := zero_lt_one.trans_le ((le_max_left _ _).trans hscale)
  have hscaled : Λ ≤ factor * scale := by
    simpa only [mul_comm] using (div_le_iff₀ hf).mp ((le_max_right _ _).trans hscale)
  have hM : (factor * scale) ^ θ = M := by
    rw [Real.mul_rpow hf.le hscale₀.le, hpower]
  obtain ⟨hreset, hbound⟩ := haffine (factor * scale) hscaled
  rw [hM] at hreset hbound
  refine ⟨?_, ?_⟩
  · exact le_of_mul_le_mul_left
      (by simpa only [mul_assoc, mul_comm ε factor] using hreset.trans (min_le_left _ _)) hf
  · intro t ht x U A
    obtain ⟨hdiv, hstrain, hTaylor⟩ := hbound t ht x
    have hstrainBudget : budget * factor ^ 2 ≤ ε := (le_div_iff₀ (sq_pos_of_pos hf)).mp
      ((min_le_right _ _).trans (min_le_left _ _))
    refine ⟨hdiv, hstrain.trans ?_, ?_⟩
    · rw [show budget * (factor * scale) ^ 2 = (budget * factor ^ 2) * scale ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hstrainBudget (sq_nonneg _)
    intro y hy
    have hdist : ‖y - x‖ ≤ (R * factor) / (factor * scale) := by
      rwa [show R * factor / (factor * scale) = R / scale by field_simp [hf.ne', hscale₀.ne']]
    have hremBudget : budget * factor ≤ ε := (le_div_iff₀ hf).mp ((min_le_right _ _).trans (min_le_right _ _))
    exact (hTaylor y hdist).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hremBudget hscale₀.le)

end NavierStokes
