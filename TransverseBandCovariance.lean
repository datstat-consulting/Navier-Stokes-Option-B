import TransversePolarization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Count

/-!
# Diffusion of transverse Fourier covariances

The covariance is formed with a nonnegative spectral weight. The viscous
covariance uses the same weight multiplied by squared frequency. A lower
frequency bound on the weighted band therefore controls the viscous covariance
in every transverse direction.
-/

open Filter MeasureTheory Set
open scoped ComplexOrder Matrix

namespace NavierStokes

variable {X : Type*} [MeasurableSpace X]

/-- The weighted Gram matrix of the two transverse amplitudes. -/
noncomputable def transverseBandCovariance (μ : Measure X) (weight : X → ℝ)
    (amp : X → Fin 2 → ℂ) : TransverseCovariance :=
  Matrix.of fun i j => ∫ x, (weight x : ℂ) * (amp x i * star (amp x j)) ∂μ

/-- The covariance derivative contributed by a forcing of the amplitudes. -/
noncomputable def transverseBandCovarianceSource (μ : Measure X) (weight : X → ℝ)
    (amp source : X → Fin 2 → ℂ) : TransverseCovariance :=
  Matrix.of fun i j => ∫ x, (weight x : ℂ) * (source x i * star (amp x j) + amp x i * star (source x j)) ∂μ

private theorem posSemidef_transverse_rankOne (a : Fin 2 → ℂ) :
    (Matrix.vecMulVec a (star a)).PosSemidef := by
  let C : Matrix Unit (Fin 2) ℂ := Matrix.replicateRow Unit (star a)
  have h : Cᴴ * C = Matrix.vecMulVec a (star a) := by
    ext i j
    simp [C, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self C

theorem transverseBandCovariance_posSemidef {μ : Measure X} {weight : X → ℝ} {amp : X → Fin 2 → ℂ}
    (hweight : ∀ᵐ x ∂μ, 0 ≤ weight x)
    (hint : ∀ i j, Integrable (fun x => (weight x : ℂ) * (amp x i * star (amp x j))) μ) :
    (transverseBandCovariance μ weight amp).PosSemidef := by
  let C := transverseBandCovariance μ weight amp
  let M (x : X) : TransverseCovariance := (weight x : ℂ) • Matrix.vecMulVec (amp x) (star (amp x))
  have hm (i j : Fin 2) : Integrable (fun x => M x i j) μ := hint i j
  have hC (i j : Fin 2) : C i j = ∫ x, M x i j ∂μ := rfl
  change C.PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · show Cᴴ = C
    ext i j
    rw [Matrix.conjTranspose_apply, hC j i, hC i j]
    calc
      _ = ∫ x, star (M x j i) ∂μ := by
        simpa only [Complex.star_def] using (integral_conj (μ := μ) (f := fun x => M x j i)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        change star ((weight x : ℂ) * (amp x j * star (amp x i))) =
          (weight x : ℂ) * (amp x i * star (amp x j))
        rw [star_mul', star_mul', star_star, show star (weight x : ℂ) = (weight x : ℂ) by simp]
        ring
  · intro z
    let g (i j : Fin 2) (x : X) := star (z i) * (M x i j * z j)
    have hg (i j : Fin 2) : Integrable (g i j) μ := ((hm i j).mul_const (z j)).const_mul _
    have he (i j : Fin 2) : star (z i) * (C i j * z j) = ∫ x, g i j x ∂μ := by
      rw [hC]
      calc
        _ = (star (z i) * z j) * ∫ x, M x i j ∂μ := by ring
        _ = ∫ x, (star (z i) * z j) * M x i j ∂μ := by
          simpa only [smul_eq_mul] using (integral_smul (μ := μ) (star (z i) * z j) (fun x => M x i j)).symm
        _ = _ := integral_congr_ae (Eventually.of_forall fun x => by dsimp only [g]; ring)
    have hsum (i : Fin 2) : Integrable (fun x => ∑ j, g i j x) μ :=
      integrable_finset_sum _ fun j _ => hg i j
    have hq : Integrable (fun x => star z ⬝ᵥ M x *ᵥ z) μ := by
      simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, g] using
        (integrable_finset_sum Finset.univ fun i _ => hsum i)
    have hcombine : star z ⬝ᵥ C *ᵥ z = ∫ x, star z ⬝ᵥ M x *ᵥ z ∂μ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, he]
      rw [integral_finset_sum _ (fun i _ => hsum i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun j _ => hg i j)]
    have hpoint : ∀ᵐ x ∂μ, 0 ≤ star z ⬝ᵥ M x *ᵥ z := by
      filter_upwards [hweight] with x hx
      have hM : (M x).PosSemidef := (posSemidef_transverse_rankOne (amp x)).smul
        (Complex.nonneg_iff.2 ⟨hx, by simp⟩)
      exact hM.dotProduct_mulVec_nonneg z
    have hre : (∫ x, (star z ⬝ᵥ M x *ᵥ z).re ∂μ) = (∫ x, star z ⬝ᵥ M x *ᵥ z ∂μ).re := integral_re hq
    have him : (∫ x, (star z ⬝ᵥ M x *ᵥ z).im ∂μ) = (∫ x, star z ⬝ᵥ M x *ᵥ z ∂μ).im := integral_im hq
    rw [hcombine, Complex.nonneg_iff, ← hre, ← him]
    refine ⟨integral_nonneg_of_ae (hpoint.mono fun x hx => (Complex.nonneg_iff.mp hx).1), ?_⟩
    rw [integral_congr_ae (hpoint.mono fun x hx => (Complex.nonneg_iff.mp hx).2.symm)]
    simp

/-- Diffusion on a weighted band dominates the squared lower edge of that
    band times the covariance, as an inequality of Hermitian forms. -/
theorem transverseBandCovariance_diffusion_ge {μ : Measure X} {weight speed : X → ℝ}
    {amp : X → Fin 2 → ℂ} {m : ℝ} (hweight : ∀ᵐ x ∂μ, 0 ≤ weight x)
    (hband : ∀ᵐ x ∂μ, weight x ≠ 0 → m ^ 2 ≤ speed x ^ 2)
    (henergy : ∀ i j, Integrable (fun x => (weight x : ℂ) * (amp x i * star (amp x j))) μ)
    (hdiff : ∀ i j, Integrable (fun x => ((speed x ^ 2 * weight x : ℝ) : ℂ) * (amp x i * star (amp x j))) μ) :
    (transverseBandCovariance μ (fun x => speed x ^ 2 * weight x) amp -
      ((m ^ 2 : ℝ) : ℂ) • transverseBandCovariance μ weight amp).PosSemidef := by
  let d (x : X) := (speed x ^ 2 - m ^ 2) * weight x
  have hd : ∀ᵐ x ∂μ, 0 ≤ d x := by
    filter_upwards [hweight, hband] with x hw hb
    by_cases hzero : weight x = 0
    · simp [d, hzero]
    · exact mul_nonneg (sub_nonneg.mpr (hb hzero)) hw
  have he (i j : Fin 2) (x : X) : (d x : ℂ) * (amp x i * star (amp x j)) =
      ((speed x ^ 2 * weight x : ℝ) : ℂ) * (amp x i * star (amp x j)) -
        ((m ^ 2 : ℝ) : ℂ) * ((weight x : ℂ) * (amp x i * star (amp x j))) := by
    simp only [d, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
    ring
  have hh (i j : Fin 2) := (henergy i j).const_mul (((m ^ 2 : ℝ) : ℂ))
  have hdi (i j : Fin 2) : Integrable (fun x => (d x : ℂ) * (amp x i * star (amp x j))) μ :=
    ((hdiff i j).sub (hh i j)).congr (Eventually.of_forall fun x => (he i j x).symm)
  have hmat : transverseBandCovariance μ d amp = transverseBandCovariance μ (fun x => speed x ^ 2 * weight x) amp -
      ((m ^ 2 : ℝ) : ℂ) • transverseBandCovariance μ weight amp := by
    ext i j
    simp only [transverseBandCovariance, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, he]
    rw [integral_sub (hdiff i j) (hh i j)]
    congr 1
    simpa only [smul_eq_mul] using (integral_smul (μ := μ) ((m ^ 2 : ℝ) : ℂ)
      (fun x => (weight x : ℂ) * (amp x i * star (amp x j))))
  rw [← hmat]
  exact transverseBandCovariance_posSemidef hd hdi

/-- A finite Galerkin band inherits its covariance equation from the mode
    equations. Each mode keeps its own viscous multiplier in the sum. -/
theorem hasDerivWithinAt_transverseBandCovariance_count [Fintype X] [MeasurableSingletonClass X]
    {weight speed : X → ℝ} {amp : ℝ → X → Fin 2 → ℂ} {source : X → Fin 2 → ℂ}
    {ν t : ℝ} {J : Set ℝ} {A : TransverseCovariance}
    (hamp : ∀ x i, HasDerivWithinAt (fun s => amp s x i)
      ((-(A *ᵥ amp t x) - ((ν * speed x ^ 2 : ℝ) : ℂ) • amp t x + source x) i) J t) :
    let C (s : ℝ) := transverseBandCovariance Measure.count weight (amp s)
    let D := transverseBandCovariance Measure.count (fun x => speed x ^ 2 * weight x) (amp t)
    let S := transverseBandCovarianceSource Measure.count weight (amp t) source
    ∀ i j, HasDerivWithinAt (fun s => C s i j)
      ((-(A * C t) - C t * Aᴴ - ((2 * ν : ℝ) : ℂ) • D + S) i j) J t := by
  intro C D S i j
  let d (x : X) : Fin 2 → ℂ := -(A *ᵥ amp t x) - ((ν * speed x ^ 2 : ℝ) : ℂ) • amp t x + source x
  let M (x : X) : TransverseCovariance := (weight x : ℂ) • Matrix.vecMulVec (amp t x) (star (amp t x))
  let N (x : X) : TransverseCovariance := (speed x ^ 2 : ℂ) • M x
  let B (x : X) : TransverseCovariance := (weight x : ℂ) •
    (Matrix.vecMulVec (source x) (star (amp t x)) + Matrix.vecMulVec (amp t x) (star (source x)))
  have hCsum : C t = ∑ x, M x := by
    ext k l
    simp only [C, M, transverseBandCovariance, Matrix.of_apply, integral_count, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
  have hDsum : D = ∑ x, N x := by
    ext k l
    simp only [D, N, M, transverseBandCovariance, Matrix.of_apply, integral_count, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_mul,
      Complex.ofReal_pow, mul_assoc]
  have hSsum : S = ∑ x, B x := by
    ext k l
    simp only [S, B, transverseBandCovarianceSource, Matrix.of_apply, integral_count, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hmode (x : X) : (weight x : ℂ) * (d x i * star (amp t x j) + amp t x i * star (d x j)) =
      (-(A * M x) - M x * Aᴴ - ((2 * ν : ℝ) : ℂ) • N x + B x) i j := by
    have hνstar : star (ν : ℂ) = (ν : ℂ) := by simp
    have hsstar : star ((speed x : ℂ) ^ 2) = (speed x : ℂ) ^ 2 := by rw [← Complex.ofReal_pow]; simp
    simp only [d, M, N, B, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Pi.star_apply, star_add, star_sub, star_neg, star_mul', Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat, hνstar, hsstar]
    ring
  have hterm (x : X) : HasDerivWithinAt (fun s => (weight x : ℂ) * (amp s x i * star (amp s x j)))
      ((weight x : ℂ) * (d x i * star (amp t x j) + amp t x i * star (d x j))) J t := by
    have hj : HasDerivWithinAt (fun s => star (amp s x j)) (star (d x j)) J t :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hamp x j)
    exact ((hamp x i).mul hj).const_mul (weight x : ℂ)
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun x _ => hterm x
  convert hsum using 1
  · funext s
    exact integral_count _
  · rw [hCsum, hDsum, hSsum]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Matrix.sum_apply, hmode]

/-- The first-hit invariant uses the lower edge of the Fourier band for its
    viscous rate. The cone error is absorbed before charging external work. -/
theorem hasDerivWithinAt_transverseBandInvariant_payment {μ : Measure X} {weight speed : X → ℝ}
    {amp : ℝ → X → Fin 2 → ℂ} {freq : ℝ → ℝ} {t : ℝ} {J : Set ℝ}
    {ν edge freqErr α ε δ K ρ : ℝ} {A R Q : TransverseCovariance}
    (hweight : ∀ᵐ x ∂μ, 0 ≤ weight x)
    (hband : ∀ᵐ x ∂μ, weight x ≠ 0 → (edge * freq t) ^ 2 ≤ speed x ^ 2)
    (henergy : ∀ i j, Integrable (fun x => (weight x : ℂ) * (amp t x i * star (amp t x j))) μ)
    (hdiff : ∀ i j, Integrable (fun x => ((speed x ^ 2 * weight x : ℝ) : ℂ) * (amp t x i * star (amp t x j))) μ)
    (hfreq : HasDerivWithinAt freq (freq t * A.trace.re + freqErr) J t)
    (hpos : 0 ≤ freq t) (hν : 0 < ν) (hedge : 0 < edge) (hδ : 0 < δ)
    (hfreqErr : freqErr ≤ α * freq t) (hε : 0 ≤ ε) (hcone : α + 2 * ε / δ ≤ (ν * edge ^ 2 / 2) * freq t ^ 2)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) :
    let C (s : ℝ) := transverseBandCovariance μ weight (amp s)
    let D := transverseBandCovariance μ (fun x => speed x ^ 2 * weight x) (amp t)
    (∀ i j, HasDerivWithinAt (fun s => C s i j)
      ((-(A * C t) - C t * Aᴴ - ((2 * ν : ℝ) : ℂ) • D + (R + Q)) i j) J t) →
    0 < transverseEnergy (C t) →
    δ ≤ transverseDet (normalizedTransverseCovariance (C t)) →
    (∀ i j, ‖Q i j‖ ≤ ε * transverseEnergy (C t)) →
    (∀ i j, ‖R i j‖ ≤ K * Real.sqrt (freq t) * ρ * Real.sqrt (transverseEnergy (C t))) →
    ∃ I', HasDerivWithinAt (fun s => affinePacketInvariant (freq s) (C s)) I' J t ∧
      I' + (ν * edge ^ 2) * freq t ^ 2 * affinePacketInvariant (freq t) (C t) ≤
        (2 * K / (Real.sqrt δ * Real.sqrt (Real.sqrt δ))) ^ 2 / (2 * (ν * edge ^ 2)) * ρ ^ 2 := by
  intro C D hC hE hpol hQ hR
  let D' := ((2 * ν : ℝ) : ℂ) • (D - (((edge * freq t) ^ 2 : ℝ) : ℂ) • C t)
  have hD' : D'.PosSemidef := (transverseBandCovariance_diffusion_ge hweight hband henergy hdiff).smul
    (Complex.nonneg_iff.2 ⟨by simpa only [Complex.ofReal_re] using mul_nonneg zero_le_two hν.le, by simp⟩)
  have hC' (i j : Fin 2) : HasDerivWithinAt (fun s => C s i j)
      ((-(A * C t) - C t * Aᴴ - ((2 * (ν * edge ^ 2) * freq t ^ 2 : ℝ) : ℂ) • C t + (R + Q - D')) i j) J t := by
    have hscalar : ((2 * (ν * edge ^ 2) * freq t ^ 2 : ℝ) : ℂ) =
        ((2 * ν : ℝ) : ℂ) * (((edge * freq t) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have heq : -(A * C t) - C t * Aᴴ - ((2 * (ν * edge ^ 2) * freq t ^ 2 : ℝ) : ℂ) • C t + (R + Q - D') =
        -(A * C t) - C t * Aᴴ - ((2 * ν : ℝ) : ℂ) • D + (R + Q) := by
      dsimp only [D']
      rw [smul_sub, hscalar, ← smul_smul]
      abel
    rw [heq]
    exact hC i j
  have hpsd : (C t).PosSemidef := transverseBandCovariance_posSemidef hweight henergy
  have hI : 0 ≤ affinePacketInvariant (freq t) (C t) := mul_nonneg hpos (Real.sqrt_nonneg (transverseDet (C t)))
  have hc := (affinePacketInvariant_cone_le hpos hpsd hE hδ hpol hfreqErr hε hQ).trans
    (mul_le_mul_of_nonneg_right hcone hI)
  exact hasDerivWithinAt_affinePacketInvariant_payment_of_coercive_diffusion hfreq hC' hpos
    (mul_pos hν (pow_pos hedge 2)) hpsd hE hδ hpol hD' hc hK hρ hR

/-- For a Galerkin band, the invariant estimate follows from the individual
    mode equations with separate cone and external forcings. -/
theorem hasDerivWithinAt_transverseGalerkinInvariant_payment [Fintype X] [MeasurableSingletonClass X]
    {weight speed : X → ℝ} {amp : ℝ → X → Fin 2 → ℂ} {forcing cone : X → Fin 2 → ℂ}
    {freq : ℝ → ℝ} {t : ℝ} {J : Set ℝ} {ν edge freqErr α ε δ K ρ : ℝ} {A : TransverseCovariance}
    (hweight : ∀ x, 0 ≤ weight x) (hband : ∀ x, weight x ≠ 0 → (edge * freq t) ^ 2 ≤ speed x ^ 2)
    (hamp : ∀ x i, HasDerivWithinAt (fun s => amp s x i)
      ((-(A *ᵥ amp t x) - ((ν * speed x ^ 2 : ℝ) : ℂ) • amp t x + (forcing x + cone x)) i) J t)
    (hfreq : HasDerivWithinAt freq (freq t * A.trace.re + freqErr) J t)
    (hpos : 0 ≤ freq t) (hν : 0 < ν) (hedge : 0 < edge) (hδ : 0 < δ)
    (hfreqErr : freqErr ≤ α * freq t) (hε : 0 ≤ ε) (hcone : α + 2 * ε / δ ≤ (ν * edge ^ 2 / 2) * freq t ^ 2)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) :
    let C (s : ℝ) := transverseBandCovariance Measure.count weight (amp s)
    let R := transverseBandCovarianceSource Measure.count weight (amp t) forcing
    let Q := transverseBandCovarianceSource Measure.count weight (amp t) cone
    0 < transverseEnergy (C t) →
    δ ≤ transverseDet (normalizedTransverseCovariance (C t)) →
    (∀ i j, ‖Q i j‖ ≤ ε * transverseEnergy (C t)) →
    (∀ i j, ‖R i j‖ ≤ K * Real.sqrt (freq t) * ρ * Real.sqrt (transverseEnergy (C t))) →
    ∃ I', HasDerivWithinAt (fun s => affinePacketInvariant (freq s) (C s)) I' J t ∧
      I' + (ν * edge ^ 2) * freq t ^ 2 * affinePacketInvariant (freq t) (C t) ≤
        (2 * K / (Real.sqrt δ * Real.sqrt (Real.sqrt δ))) ^ 2 / (2 * (ν * edge ^ 2)) * ρ ^ 2 := by
  intro C R Q hE hpol hQ hR
  have hsplit : transverseBandCovarianceSource Measure.count weight (amp t) (fun x => forcing x + cone x) = R + Q := by
    ext i j
    simp only [transverseBandCovarianceSource, Matrix.of_apply, R, Q, Matrix.add_apply, integral_count,
      Pi.add_apply, star_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hC := hasDerivWithinAt_transverseBandCovariance_count (weight := weight) hamp
  dsimp only at hC
  rw [hsplit] at hC
  exact hasDerivWithinAt_transverseBandInvariant_payment (μ := Measure.count) (Eventually.of_forall hweight)
    (Eventually.of_forall hband) (fun _ _ => Integrable.of_finite) (fun _ _ => Integrable.of_finite)
    hfreq hpos hν hedge hδ hfreqErr hε hcone hK hρ hC hE hpol hQ hR

end NavierStokes
