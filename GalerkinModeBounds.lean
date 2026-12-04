import GalerkinMassBound

/-!
# Bounds at a fixed frequency

A uniform bound on Fourier mass controls the absolute size and time Lipschitz
constant of any given coefficient, uniformly in the cutoff.
-/

open Set

namespace NavierStokes

theorem norm_modeValue_le_modeMass {S : Finset WaveVector} (a : ModeState S) (k : WaveVector) :
    ‖modeValue S a k‖ ≤ modeMass S a := by
  classical
  by_cases hk : k ∈ S
  · exact Finset.single_le_sum (fun l _ => norm_nonneg (modeValue S a l)) hk
  · simpa only [modeValue_of_notMem _ hk, norm_zero] using modeMass_nonneg a

theorem norm_projectedConvection_le_modeMass {S : Finset WaveVector} (a b : ModeState S)
    (k : WaveVector) : ‖projectedConvection S a b k‖ ≤
      12 * (2 * Real.pi * Real.sqrt (waveLengthSq k)) * (modeMass S a * modeMass S b) := by
  let ω := 2 * Real.pi * Real.sqrt (waveLengthSq k)
  have hsum : (∑ l ∈ S, ‖modeValue S a l‖ * ‖modeValue S b (k - l)‖) ≤
      modeMass S a * modeMass S b := by
    calc
      _ ≤ ∑ l ∈ S, ‖modeValue S a l‖ * modeMass S b := by
        apply Finset.sum_le_sum
        intro l _
        exact mul_le_mul_of_nonneg_left (norm_modeValue_le_modeMass b _) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; rfl
  calc
    ‖projectedConvection S a b k‖ ≤ 4 * ‖convectiveCoefficient S a b k‖ := norm_lerayMode_le k _
    _ ≤ 4 * (3 * ω * ∑ l ∈ S, ‖modeValue S a l‖ * ‖modeValue S b (k - l)‖) :=
      mul_le_mul_of_nonneg_left (norm_convectiveCoefficient_le S a b k) (by norm_num)
    _ ≤ 4 * (3 * ω * (modeMass S a * modeMass S b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by dsimp [ω]; positivity)) (by norm_num)
    _ = _ := by dsimp [ω]; ring

noncomputable def modeTimeBound (ν : ℝ) (k : WaveVector) (M : ℝ) : ℝ :=
  12 * (2 * Real.pi * Real.sqrt (waveLengthSq k)) * M ^ 2 + viscousRate ν k * M

theorem modeTimeBound_nonneg {ν M : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) (k : WaveVector) :
    0 ≤ modeTimeBound ν k M := by
  have := viscousRate_nonneg hν k
  unfold modeTimeBound
  positivity

theorem norm_galerkinRhs_le_modeTimeBound {ν M : ℝ} {S : Finset WaveVector}
    (hν : 0 ≤ ν) {a : ModeState S} (ha : modeMass S a ≤ M) (k : {m // m ∈ S}) :
    ‖galerkinRhs ν S a k‖ ≤ modeTimeBound ν k M := by
  have hM : 0 ≤ M := (modeMass_nonneg a).trans ha
  have hh : 0 ≤ viscousRate ν k := viscousRate_nonneg hν k
  have hka : ‖a k‖ ≤ M := by
    rw [← modeValue_of_mem a k.property]
    exact (norm_modeValue_le_modeMass a k).trans ha
  calc
    ‖galerkinRhs ν S a k‖ ≤ ‖-projectedConvection S a a k‖ + ‖(viscousRate ν k : ℂ) • a k‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh, modeTimeBound, sq]
      exact add_le_add ((norm_projectedConvection_le_modeMass a a k).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul ha ha (modeMass_nonneg a) hM) (by positivity)))
        (mul_le_mul_of_nonneg_left hka hh)

/-- Uniform equicontinuity at each fixed frequency, including frequencies outside the cutoff. -/
theorem lipschitzOnWith_galerkin_mode {ν M T : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (hν : 0 ≤ ν) (hM : 0 ≤ M) (ha : ∀ t ∈ Icc 0 T, HasDerivAt a (galerkinRhs ν S (a t)) t)
    (hbound : ∀ t ∈ Icc 0 T, modeMass S (a t) ≤ M) (k : WaveVector) :
    LipschitzOnWith (modeTimeBound ν k M).toNNReal (fun t => modeValue S (a t) k) (Icc 0 T) := by
  classical
  by_cases hk : k ∈ S
  · let k' : {m // m ∈ S} := ⟨k, hk⟩
    have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
        HasDerivAt (fun s => modeValue S (a s) k) (galerkinRhs ν S (a t) k') t := by
      have h := (ContinuousLinearMap.proj k' : ModeState S →L[ℝ] ComplexVelocity).hasFDerivAt.comp_hasDerivAt t
        (ha t ht)
      simpa only [modeValue_of_mem _ hk] using h
    apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_deriv_le
      (fun t ht => (hd t ht).differentiableAt)
    intro t ht
    rw [(hd t ht).deriv, Real.toNNReal_of_nonneg (modeTimeBound_nonneg hν hM k)]
    exact norm_galerkinRhs_le_modeTimeBound hν (hbound t ht) k'
  · simpa only [modeValue_of_notMem _ hk] using
      (LipschitzWith.const (0 : ComplexVelocity)).weaken (zero_le (modeTimeBound ν k M).toNNReal)
        |>.lipschitzOnWith (s := Icc 0 T)

end NavierStokes
