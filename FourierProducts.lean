import FourierSynthesis
import FourierRegularity

/-!
# Product of synthesized Fourier series

Absolute convergence permits summing over pairs of input frequencies and
then grouping them by output frequency.
-/

namespace NavierStokes

noncomputable def scalarConvolution (a b : WaveVector → ℂ) (k : WaveVector) : ℂ :=
  ∑' l, a l * b (k - l)

private def convolutionReindex : WaveVector × WaveVector ≃ WaveVector × WaveVector where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.1 + z.2, z.1)
  left_inv z := by
    apply Prod.ext
    · change z.2 + (z.1 - z.2) = z.1
      abel
    · rfl
  right_inv z := by
    apply Prod.ext
    · rfl
    · change z.1 + z.2 - z.1 = z.2
      abel

private theorem summable_norm_mul_pair {a b : WaveVector → ℂ}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) :
    Summable (fun z : WaveVector × WaveVector => ‖a z.1‖ * ‖b z.2‖) := by
  apply (summable_prod_of_nonneg fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _)).mpr
  refine ⟨fun k => hb.mul_left (‖a k‖), ?_⟩
  simpa only [hb.tsum_mul_left] using ha.mul_right (∑' k, ‖b k‖)

private theorem summable_norm_scalarConvolution_pairs {a b : WaveVector → ℂ}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) :
    Summable (fun z : WaveVector × WaveVector => ‖a z.2 * b (z.1 - z.2)‖) := by
  let F (z : WaveVector × WaveVector) := ‖a z.1‖ * ‖b z.2‖
  have hF : Summable F := summable_norm_mul_pair (a := a) (b := b) ha hb
  have h : Summable (F ∘ convolutionReindex) := (convolutionReindex.summable_iff (f := F)).mpr hF
  change Summable (fun z : WaveVector × WaveVector => ‖a z.2‖ * ‖b (z.1 - z.2)‖) at h
  simpa only [norm_mul] using h

theorem summable_norm_scalarConvolution_terms {a b : WaveVector → ℂ}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) (k : WaveVector) :
    Summable (fun l => ‖a l * b (k - l)‖) :=
  ((summable_prod_of_nonneg (fun z => norm_nonneg (a z.2 * b (z.1 - z.2)))).mp
    (summable_norm_scalarConvolution_pairs ha hb)).1 k

theorem summable_norm_scalarConvolution {a b : WaveVector → ℂ}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) :
    Summable (fun k => ‖scalarConvolution a b k‖) :=
  (summable_norm_scalarConvolution_pairs ha hb).prod.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_tsum_le_tsum_norm (summable_norm_scalarConvolution_terms ha hb k))

/-- Multiplication in space is convolution of the absolutely summable coefficients. -/
theorem scalarFourierSeries_mul {a b : WaveVector → ℂ}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) (x : Space) :
    scalarFourierSeries a x * scalarFourierSeries b x = scalarFourierSeries (scalarConvolution a b) x := by
  let f k := a k * modeCharacter k x
  let g k := b k * modeCharacter k x
  have hf : Summable f := Summable.of_norm (by simpa only [f, norm_mul, norm_modeCharacter, mul_one] using ha)
  have hg : Summable g := Summable.of_norm (by simpa only [g, norm_mul, norm_modeCharacter, mul_one] using hb)
  let F (z : WaveVector × WaveVector) := f z.1 * g z.2
  have hFNorm : Summable (fun z => ‖F z‖) := by
    change Summable (fun z : WaveVector × WaveVector =>
      ‖(a z.1 * modeCharacter z.1 x) * (b z.2 * modeCharacter z.2 x)‖)
    simpa only [norm_mul, norm_modeCharacter, mul_one] using summable_norm_mul_pair (a := a) (b := b) ha hb
  have hF : Summable F := hFNorm.of_norm
  have hr : Summable (F ∘ convolutionReindex) := (convolutionReindex.summable_iff (f := F)).mpr hF
  change (∑' k, f k) * (∑' k, g k) = scalarFourierSeries (scalarConvolution a b) x
  calc
    _ = ∑' z, F z := hf.tsum_mul_tsum hg hF
    _ = ∑' z, (F ∘ convolutionReindex) z := (convolutionReindex.tsum_eq F).symm
    _ = ∑' k, ∑' l, f l * g (k - l) := hr.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro k
      change (∑' l, f l * g (k - l)) = (∑' l, a l * b (k - l)) * modeCharacter k x
      rw [← (summable_norm_scalarConvolution_terms ha hb k).of_norm.tsum_mul_right]
      apply tsum_congr
      intro l
      have hχ := modeCharacter_add l (k - l) x
      rw [show l + (k - l) = k by abel] at hχ
      simp only [f, g, hχ]
      ring

theorem partialFourierCoeff_scalarConvolution {a b : WaveVector → ℂ}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖))
    (ha₁ : Summable (fun k => waveWeight 1 k * ‖a k‖)) (hb₁ : Summable (fun k => waveWeight 1 k * ‖b k‖))
    (i : Fin 3) (k : WaveVector) :
    partialFourierCoeff i (scalarConvolution a b) k =
      scalarConvolution (partialFourierCoeff i a) b k + scalarConvolution a (partialFourierCoeff i b) k := by
  have hsa : Summable (fun l => ‖partialFourierCoeff i a l‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weight_partialFourierCoeff 0 i ha₁
  have hsb : Summable (fun l => ‖partialFourierCoeff i b l‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weight_partialFourierCoeff 0 i hb₁
  have h₁ := (summable_norm_scalarConvolution_terms hsa hb k).of_norm
  have h₂ := (summable_norm_scalarConvolution_terms ha hsb k).of_norm
  change (frequencyUnit * (k i : ℂ)) * (∑' l, a l * b (k - l)) =
    (∑' l, partialFourierCoeff i a l * b (k - l)) + ∑' l, a l * partialFourierCoeff i b (k - l)
  rw [← (summable_norm_scalarConvolution_terms ha hb k).of_norm.tsum_mul_left, ← h₁.tsum_add h₂]
  apply tsum_congr
  intro l
  simp only [partialFourierCoeff, Pi.sub_apply, Int.cast_sub]
  ring

theorem fullConvection_component_eq_sum {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) (k : WaveVector) (i : Fin 3) :
    fullConvection a b k i = ∑ j : Fin 3,
      (frequencyUnit * (k j : ℂ)) * scalarConvolution (fun l => a l j) (fun l => b l i) k := by
  have hA (j : Fin 3) : Summable (fun l => ‖a l j‖) :=
    ha.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => norm_le_pi_norm (a l) j)
  have hB : Summable (fun l => ‖b l i‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => norm_le_pi_norm (b l) i)
  have hterms (j : Fin 3) : Summable (fun l => a l j * b (k - l) i) :=
    (summable_norm_scalarConvolution_terms (hA j) hB k).of_norm
  let L : ComplexVelocity →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hL := L.map_tsum (summable_norm_convectionSummand ha hb k).of_norm
  change (∑' l, convectionSummand k a b l) i = ∑' l, convectionSummand k a b l i at hL
  have he (l : WaveVector) : convectionSummand k a b l i =
      ∑ j : Fin 3, (k j : ℂ) * (a l j * b (k - l) i) := by
    simp only [convectionSummand, Pi.smul_apply, smul_eq_mul, waveDot, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hsum := (sum_tsum_comm_of_summable (S := Finset.univ)
    (fun j _ => (hterms j).mul_left (k j : ℂ))).2
  change frequencyUnit * (∑' l, convectionSummand k a b l) i = _
  rw [hL]
  simp_rw [he]
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hterms j).tsum_mul_left, ← mul_assoc]
  rfl

private theorem summable_component_weight {a : WaveVector → ComplexVelocity} {p : ℕ}
    (ha : Summable (fun k => waveWeight p k * ‖a k‖)) (i : Fin 3) :
    Summable (fun k => waveWeight p k * ‖a k i‖) :=
  ha.of_nonneg_of_le (fun k => mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left (norm_le_pi_norm (a k) i) (waveWeight_nonneg p k))

/-- The infinite conservative convolution synthesizes the spatial product rule. -/
theorem fullConvection_synthesis_product_rule {a b : WaveVector → ComplexVelocity}
    (ha : ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖a k‖))
    (hb : ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖b k‖)) (x : Space) (i : Fin 3) :
    scalarFourierSeries (fun k => fullConvection a b k i) x =
      ∑ j : Fin 3, (complexSpatialDerivative j (fun y => velocityFourierSeries a y j) x *
          velocityFourierSeries b x i + velocityFourierSeries a x j *
          complexSpatialDerivative j (fun y => velocityFourierSeries b y i) x) := by
  let α (j : Fin 3) k := a k j
  let β k := b k i
  let A j := scalarConvolution (partialFourierCoeff j (α j)) β
  let B j := scalarConvolution (α j) (partialFourierCoeff j β)
  have hma : Summable (fun l => ‖a l‖) := by simpa only [waveWeight, pow_zero, one_mul] using ha 0
  have hmb : Summable (fun l => ‖b l‖) := by simpa only [waveWeight, pow_zero, one_mul] using hb 0
  have ha₀ (j : Fin 3) : Summable (fun l => ‖α j l‖) := by
    simpa only [α, waveWeight, pow_zero, one_mul] using summable_component_weight (ha 0) j
  have hb₀ : Summable (fun l => ‖β l‖) := by
    simpa only [β, waveWeight, pow_zero, one_mul] using summable_component_weight (hb 0) i
  have ha₁ (j : Fin 3) : Summable (fun l => waveWeight 1 l * ‖α j l‖) := summable_component_weight (ha 1) j
  have hb₁ : Summable (fun l => waveWeight 1 l * ‖β l‖) := summable_component_weight (hb 1) i
  have hpa (j : Fin 3) : Summable (fun l => ‖partialFourierCoeff j (α j) l‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weight_partialFourierCoeff 0 j (ha₁ j)
  have hpb (j : Fin 3) : Summable (fun l => ‖partialFourierCoeff j β l‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weight_partialFourierCoeff 0 j hb₁
  have hA (j : Fin 3) : Summable (fun k => A j k * modeCharacter k x) :=
    Summable.of_norm (by simpa only [norm_mul, norm_modeCharacter, mul_one] using summable_norm_scalarConvolution (hpa j) hb₀)
  have hB (j : Fin 3) : Summable (fun k => B j k * modeCharacter k x) :=
    Summable.of_norm (by simpa only [norm_mul, norm_modeCharacter, mul_one] using summable_norm_scalarConvolution (ha₀ j) (hpb j))
  have he (k : WaveVector) : fullConvection a b k i = ∑ j : Fin 3, (A j k + B j k) := by
    rw [fullConvection_component_eq_sum hma hmb]
    exact Finset.sum_congr rfl fun j _ => partialFourierCoeff_scalarConvolution (ha₀ j) hb₀ (ha₁ j) hb₁ j k
  calc
    _ = ∑' k, ∑ j : Fin 3, (A j k * modeCharacter k x + B j k * modeCharacter k x) := by
      unfold scalarFourierSeries
      apply tsum_congr
      intro k
      simp only [he, Finset.sum_mul, add_mul]
    _ = ∑ j : Fin 3, (∑' k, (A j k * modeCharacter k x + B j k * modeCharacter k x)) :=
      (sum_tsum_comm_of_summable (fun j _ => (hA j).add (hB j))).2.symm
    _ = ∑ j : Fin 3, (scalarFourierSeries (A j) x + scalarFourierSeries (B j) x) :=
      Finset.sum_congr rfl fun j _ => (hA j).tsum_add (hB j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change scalarFourierSeries (scalarConvolution (partialFourierCoeff j (α j)) β) x +
        scalarFourierSeries (scalarConvolution (α j) (partialFourierCoeff j β)) x = _
      rw [← scalarFourierSeries_mul (hpa j) hb₀, ← scalarFourierSeries_mul (ha₀ j) (hpb j),
        ← scalarFourierSeries_partial (ha₀ j) (ha₁ j), ← scalarFourierSeries_partial hb₀ hb₁]
      rfl

/-- For a solenoidal first input, the synthesized convection is the advective term. -/
theorem fullConvection_synthesis_advection {a b : WaveVector → ComplexVelocity}
    (ha : ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖a k‖))
    (hb : ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖b k‖))
    (hdiv : ∀ k, waveDot k (a k) = 0) (x : Space) (i : Fin 3) :
    scalarFourierSeries (fun k => fullConvection a b k i) x =
      ∑ j : Fin 3, velocityFourierSeries a x j * complexSpatialDerivative j (fun y => velocityFourierSeries b y i) x := by
  rw [fullConvection_synthesis_product_rule ha hb, Finset.sum_add_distrib, ← Finset.sum_mul,
    velocityFourierSeries_solenoidal ha hdiv x, zero_mul, zero_add]

end NavierStokes
