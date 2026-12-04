import GalerkinStrongLimit

/-!
# Convection on summable Fourier amplitudes

The conservative convolution is absolutely summable at each output frequency,
and is continuous with respect to the Fourier mass norm on both inputs.
-/

open Filter
open scoped Topology

namespace NavierStokes

noncomputable def fourierMass (a : WaveVector → ComplexVelocity) : ℝ := ∑' k, ‖a k‖

theorem fourierMass_nonneg (a : WaveVector → ComplexVelocity) : 0 ≤ fourierMass a :=
  tsum_nonneg fun _ => norm_nonneg _

theorem norm_le_fourierMass {a : WaveVector → ComplexVelocity} (ha : Summable (fun k => ‖a k‖))
    (k : WaveVector) : ‖a k‖ ≤ fourierMass a :=
  ha.le_tsum k (fun _ _ => norm_nonneg _)

theorem summable_modeValue_norm {S : Finset WaveVector} (a : ModeState S) :
    Summable (fun k => ‖modeValue S a k‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) (sum_norm_modeValue_le_modeMass a)

theorem fourierMass_modeValue {S : Finset WaveVector} (a : ModeState S) :
    fourierMass (modeValue S a) = modeMass S a := by
  rw [fourierMass, modeMass]
  exact tsum_eq_sum (fun k hk => by simp [hk])

theorem summable_fourier_norm_sub {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) :
    Summable (fun k => ‖a k - b k‖) :=
  (ha.add hb).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)

noncomputable def convectionSummand (k : WaveVector) (a b : WaveVector → ComplexVelocity)
    (l : WaveVector) : ComplexVelocity := waveDot k (a l) • b (k - l)

noncomputable def fullProjectedConvection (a b : WaveVector → ComplexVelocity)
    (k : WaveVector) : ComplexVelocity :=
  lerayMode k (frequencyUnit • ∑' l, convectionSummand k a b l)

theorem fullProjectedConvection_modeValue {S : Finset WaveVector} (a b : ModeState S)
    (k : WaveVector) : fullProjectedConvection (modeValue S a) (modeValue S b) k =
      projectedConvection S a b k := by
  unfold fullProjectedConvection projectedConvection convectiveCoefficient
  rw [tsum_eq_sum (s := S) (fun l hl => by simp [convectionSummand, hl])]
  rfl

private theorem norm_convectionSummand_le {b : WaveVector → ComplexVelocity}
    (hb : Summable (fun l => ‖b l‖)) (k : WaveVector) (a : WaveVector → ComplexVelocity) (l : WaveVector) :
    ‖convectionSummand k a b l‖ ≤ (3 * Real.sqrt (waveLengthSq k) * fourierMass b) * ‖a l‖ := by
  rw [convectionSummand, norm_smul]
  calc
    _ ≤ (3 * Real.sqrt (waveLengthSq k) * ‖a l‖) * fourierMass b :=
      mul_le_mul (norm_waveDot_le k (a l)) (norm_le_fourierMass hb _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem summable_norm_convectionSummand {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖)) (k : WaveVector) :
    Summable (fun l => ‖convectionSummand k a b l‖) :=
  (ha.mul_left (3 * Real.sqrt (waveLengthSq k) * fourierMass b)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_convectionSummand_le hb k a)

theorem norm_fullProjectedConvection_le {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖)) (k : WaveVector) :
    ‖fullProjectedConvection a b k‖ ≤ 12 * (2 * Real.pi * Real.sqrt (waveLengthSq k)) *
      (fourierMass a * fourierMass b) := by
  let C := 3 * Real.sqrt (waveLengthSq k) * fourierMass b
  have hsum := summable_norm_convectionSummand ha hb k
  have hle : ‖∑' l, convectionSummand k a b l‖ ≤ C * fourierMass a := by
    refine (norm_tsum_le_tsum_norm hsum).trans ?_
    change (∑' l, ‖convectionSummand k a b l‖) ≤ C * ∑' l, ‖a l‖
    rw [← ha.tsum_mul_left C]
    exact hsum.tsum_le_tsum (norm_convectionSummand_le hb k a) (ha.mul_left C)
  calc
    _ ≤ 4 * ‖frequencyUnit • ∑' l, convectionSummand k a b l‖ := norm_lerayMode_le k _
    _ = 4 * ((2 * Real.pi) * ‖∑' l, convectionSummand k a b l‖) := by rw [norm_smul, norm_frequencyUnit]
    _ ≤ 4 * ((2 * Real.pi) * (C * fourierMass a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num)
    _ = _ := by dsimp [C]; ring

private theorem lerayMode_add (k : WaveVector) (a b : ComplexVelocity) :
    lerayMode k (a + b) = lerayMode k a + lerayMode k b := by
  simp only [lerayMode, waveDot_add_value, add_div, add_smul]
  abel

private theorem lerayMode_sub (k : WaveVector) (a b : ComplexVelocity) :
    lerayMode k (a - b) = lerayMode k a - lerayMode k b := by
  simp only [lerayMode, waveDot_sub_value, sub_div, sub_smul]
  abel

theorem fullProjectedConvection_diag_sub {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖)) (k : WaveVector) :
    fullProjectedConvection a a k - fullProjectedConvection b b k =
      fullProjectedConvection (a - b) a k + fullProjectedConvection b (a - b) k := by
  have hd := summable_fourier_norm_sub ha hb
  have hs₁ : Summable (convectionSummand k (a - b) a) :=
    (summable_norm_convectionSummand (a := a - b) hd ha k).of_norm
  have hs₂ : Summable (convectionSummand k b (a - b)) :=
    (summable_norm_convectionSummand (b := a - b) hb hd k).of_norm
  have he (l : WaveVector) : convectionSummand k a a l - convectionSummand k b b l =
      convectionSummand k (a - b) a l + convectionSummand k b (a - b) l := by
    simp only [convectionSummand, Pi.sub_apply, waveDot_sub_value, sub_smul, smul_sub]
    abel
  unfold fullProjectedConvection
  rw [← lerayMode_sub, ← smul_sub,
    ← (summable_norm_convectionSummand ha ha k).of_norm.tsum_sub
      (summable_norm_convectionSummand hb hb k).of_norm]
  simp_rw [he]
  rw [hs₁.tsum_add hs₂, smul_add, lerayMode_add]

theorem norm_fullProjectedConvection_diag_sub_le {a b : WaveVector → ComplexVelocity} {M : ℝ}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖))
    (haM : fourierMass a ≤ M) (hbM : fourierMass b ≤ M) (k : WaveVector) :
    ‖fullProjectedConvection a a k - fullProjectedConvection b b k‖ ≤
      (24 * (2 * Real.pi * Real.sqrt (waveLengthSq k)) * M) * fourierMass (a - b) := by
  have hd := summable_fourier_norm_sub ha hb
  have hD := fourierMass_nonneg (a - b)
  let C := 12 * (2 * Real.pi * Real.sqrt (waveLengthSq k))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [fullProjectedConvection_diag_sub ha hb]
  calc
    _ ≤ ‖fullProjectedConvection (a - b) a k‖ + ‖fullProjectedConvection b (a - b) k‖ := norm_add_le _ _
    _ ≤ C * (fourierMass (a - b) * fourierMass a) + C * (fourierMass b * fourierMass (a - b)) :=
      add_le_add (norm_fullProjectedConvection_le hd ha k) (norm_fullProjectedConvection_le hb hd k)
    _ ≤ C * (fourierMass (a - b) * M) + C * (M * fourierMass (a - b)) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haM hD) hC)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbM hD) hC)
    _ = _ := by dsimp [C]; ring

/-- Uniform Fourier mass convergence implies uniform convergence of the projected
convection at every fixed output wave number. -/
theorem tendstoUniformly_fullProjectedConvection {J : Type*} {M : ℝ}
    {a : ℕ → J → WaveVector → ComplexVelocity} {b : J → WaveVector → ComplexVelocity}
    (hM : 0 ≤ M)
    (ha : ∀ n t, Summable (fun k => ‖a n t k‖) ∧ fourierMass (a n t) ≤ M)
    (hb : ∀ t, Summable (fun k => ‖b t k‖) ∧ fourierMass (b t) ≤ M)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t, fourierMass (a n t - b t) < ε)
    (k : WaveVector) : TendstoUniformly (fun n t => fullProjectedConvection (a n t) (a n t) k)
      (fun t => fullProjectedConvection (b t) (b t) k) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let C := 24 * (2 * Real.pi * Real.sqrt (waveLengthSq k)) * M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCp : 0 < C + 1 := by linarith
  filter_upwards [hconv (ε / (C + 1)) (div_pos hε hCp)] with n hn
  intro t
  rw [dist_comm, dist_eq_norm]
  calc
    _ ≤ C * fourierMass (a n t - b t) :=
      norm_fullProjectedConvection_diag_sub_le (ha n t).1 (hb t).1 (ha n t).2 (hb t).2 k
    _ ≤ fourierMass (a n t - b t) * (C + 1) := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (by linarith) (fourierMass_nonneg _)
    _ < ε := (lt_div_iff₀ hCp).mp (hn t)

end NavierStokes
