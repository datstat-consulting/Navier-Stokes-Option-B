import GalerkinEvolution

/-!
# Synthesis of a Galerkin trajectory

The synthesized trigonometric polynomial satisfies the pressure form of
the momentum equation with the same spectral truncation on convection.
-/

open scoped ContDiff

namespace NavierStokes

noncomputable def scalarPolynomial (S : Finset WaveVector) (c : WaveVector → ℂ) (x : Space) : ℂ :=
  ∑ k ∈ S, c k * modeCharacter k x

noncomputable def velocityPolynomial (S : Finset WaveVector) (a : ModeState S) (x : Space) : ComplexVelocity :=
  fun i => scalarPolynomial S (fun k => modeValue S a k i) x

/-- The conservative coefficient collects exactly the input pairs with output frequency `k`. -/
theorem convectiveCoefficient_eq_sum_pairs (S : Finset WaveVector) (a b : ModeState S)
    (k : WaveVector) : convectiveCoefficient S a b k = frequencyUnit •
      ∑ l ∈ S, ∑ m ∈ S, if l + m = k then waveDot k (modeValue S a l) • modeValue S b m else 0 := by
  unfold convectiveCoefficient
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_eq_single (k - l)]
  · rw [if_pos (show l + (k - l) = k by abel)]
  · intro m _ hne
    apply if_neg
    intro he
    exact hne (eq_sub_of_add_eq (by rwa [add_comm]))
  · intro h
    simp [h]

noncomputable def complexSpatialDerivative (i : Fin 3) (f : Space → ℂ) (x : Space) : ℂ :=
  fderiv ℝ f x (basis i)

noncomputable def complexSpatialLaplacian (f : Space → ℂ) (x : Space) : ℂ :=
  ∑ i, complexSpatialDerivative i (complexSpatialDerivative i f) x

theorem smooth_scalarPolynomial (S : Finset WaveVector) (c : WaveVector → ℂ) :
    ContDiff ℝ ∞ (scalarPolynomial S c) :=
  ContDiff.sum fun k _ => contDiff_const.mul (smooth_modeCharacter k)

theorem velocityPolynomial_periodic (S : Finset WaveVector) (a : ModeState S) (x : Space) (i : Fin 3) :
    velocityPolynomial S a (x + basis i) = velocityPolynomial S a x := by
  funext j
  simp only [velocityPolynomial, scalarPolynomial, modeCharacter_periodic]

theorem scalarPolynomial_partial (S : Finset WaveVector) (c : WaveVector → ℂ) (x : Space) (i : Fin 3) :
    complexSpatialDerivative i (scalarPolynomial S c) x =
      scalarPolynomial S (fun k => (frequencyUnit * (k i : ℂ)) * c k) x := by
  have hf (k : WaveVector) : DifferentiableAt ℝ (fun x => c k * modeCharacter k x) x :=
    (contDiff_const.mul (smooth_modeCharacter k)).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  unfold complexSpatialDerivative scalarPolynomial
  rw [fderiv_fun_sum (fun k _ => hf k), ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hd : DifferentiableAt ℝ (modeCharacter k) x :=
    (smooth_modeCharacter k).differentiable (by simp) x
  calc
    _ = c k * fderiv ℝ (modeCharacter k) x (basis i) :=
      congrArg (fun L : Space →L[ℝ] ℂ => L (basis i)) (fderiv_const_mul hd (c k))
    _ = _ := by rw [modeCharacter_fderiv]; ring

private theorem frequencyUnit_mul_self : frequencyUnit * frequencyUnit = -((2 * Real.pi) ^ 2 : ℝ) := by
  push_cast
  unfold frequencyUnit
  calc
    _ = (2 * (Real.pi : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem scalarPolynomial_laplacian (S : Finset WaveVector) (c : WaveVector → ℂ) (x : Space) :
    complexSpatialLaplacian (scalarPolynomial S c) x =
      scalarPolynomial S (fun k => (-((2 * Real.pi) ^ 2 * waveLengthSq k) : ℝ) * c k) x := by
  unfold complexSpatialLaplacian
  have hpartial (i : Fin 3) : complexSpatialDerivative i (scalarPolynomial S c) =
      scalarPolynomial S (fun k => (frequencyUnit * (k i : ℂ)) * c k) :=
    funext fun y => scalarPolynomial_partial S c y i
  simp_rw [hpartial, scalarPolynomial_partial S]
  unfold scalarPolynomial
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hsum : ∑ i, (k i : ℂ) ^ 2 = (waveLengthSq k : ℂ) := by
    simp [waveLengthSq]
  calc
    _ = (frequencyUnit * frequencyUnit) * (∑ i, (k i : ℂ) ^ 2) * (c k * modeCharacter k x) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [frequencyUnit_mul_self, hsum]; push_cast; ring

theorem velocityPolynomial_solenoidal {S : Finset WaveVector} {a : ModeState S}
    (ha : ∀ k : {k // k ∈ S}, waveDot k (a k) = 0) (x : Space) :
    (∑ i, complexSpatialDerivative i (fun y => velocityPolynomial S a y i) x) = 0 := by
  change (∑ i, complexSpatialDerivative i (scalarPolynomial S (fun k => modeValue S a k i)) x) = 0
  simp_rw [scalarPolynomial_partial S, scalarPolynomial]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have hz : waveDot k (modeValue S a k) = 0 := by rw [modeValue_of_mem a hk]; exact ha ⟨k, hk⟩
  calc
    _ = frequencyUnit * waveDot k (modeValue S a k) * modeCharacter k x := by
      simp [waveDot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = 0 := by simp [hz]

/-- The scalar pressure Fourier amplitude that restores the gradient in
    the unprojected momentum equation. The zero mode is fixed to zero. -/
noncomputable def pressureMode (k : WaveVector) (N : ComplexVelocity) : ℂ :=
  -waveDot k N / (frequencyUnit * (waveLengthSq k : ℂ))

theorem pressureMode_gradient (k : WaveVector) (N : ComplexVelocity) (i : Fin 3) :
    (frequencyUnit * (k i : ℂ)) * pressureMode k N = lerayMode k N i - N i := by
  by_cases hk : k = 0
  · subst k
    simp [pressureMode, lerayMode]
  have hf : frequencyUnit ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
  have hs : (waveLengthSq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (waveLengthSq_pos hk).ne'
  simp only [pressureMode, lerayMode, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, complexWave]
  field_simp
  ring

noncomputable def pressurePolynomial (S : Finset WaveVector) (a : ModeState S) : Space → ℂ :=
  scalarPolynomial S (fun k => pressureMode k (convectiveCoefficient S a a k))

private theorem velocityPolynomial_time_deriv {ν t : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (ha : HasDerivAt a (galerkinRhs ν S (a t)) t) (x : Space) (i : Fin 3) :
    HasDerivAt (fun s => velocityPolynomial S (a s) x i)
      (velocityPolynomial S (galerkinRhs ν S (a t)) x i) t := by
  change HasDerivAt (fun s => ∑ k ∈ S, modeValue S (a s) k i * modeCharacter k x)
    (∑ k ∈ S, modeValue S (galerkinRhs ν S (a t)) k i * modeCharacter k x) t
  apply HasDerivAt.fun_sum
  intro k hk
  simp only [modeValue_of_mem _ hk]
  have hd : HasDerivAt (fun s => a s ⟨k, hk⟩ i) (galerkinRhs ν S (a t) ⟨k, hk⟩ i) t :=
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp ha) ⟨k, hk⟩)) i
  exact hd.mul_const _

/-- The exact momentum identity for a synthesized Galerkin trajectory.
    The convection in this equation is the synthesized coefficient sum
    on `S`, so the truncation remains explicit. -/
theorem velocityPolynomial_galerkin_momentum {ν t : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (ha : HasDerivAt a (galerkinRhs ν S (a t)) t) (x : Space) (i : Fin 3) :
    deriv (fun s => velocityPolynomial S (a s) x i) t +
      scalarPolynomial S (fun k => convectiveCoefficient S (a t) (a t) k i) x =
    (ν : ℂ) * complexSpatialLaplacian (fun y => velocityPolynomial S (a t) y i) x -
      complexSpatialDerivative i (pressurePolynomial S (a t)) x := by
  rw [(velocityPolynomial_time_deriv ha x i).deriv]
  simp only [velocityPolynomial, pressurePolynomial, scalarPolynomial_laplacian, scalarPolynomial_partial]
  simp only [scalarPolynomial, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [modeValue_of_mem _ hk, modeValue_of_mem _ hk]
  have hp := pressureMode_gradient k (convectiveCoefficient S (a t) (a t) k) i
  rw [hp]
  simp only [galerkinRhs, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    viscousRate, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

end NavierStokes
