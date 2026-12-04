import TransverseBandCovariance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The negative half-derivative norm of a packet forcing

The upper edge of the spectrum controls the covariance pairing by the
packet energy and the forcing's weighted `H⁻¹ᐟ²` norm. The same spectral
weight appears in both factors.
-/

open Filter MeasureTheory Set
open scoped Matrix

namespace NavierStokes

variable {X : Type*} [MeasurableSpace X]

/-- The `H⁻¹ᐟ²` norm on the two transverse coordinates with the spectral
    weight used to form the covariance. -/
noncomputable def transverseBandForcingNorm (μ : Measure X) (weight speed : X → ℝ)
    (forcing : X → Fin 2 → ℂ) : ℝ :=
  Real.sqrt (∫ x, (weight x / Real.sqrt (1 + speed x ^ 2)) * ∑ i, ‖forcing x i‖ ^ 2 ∂μ)

theorem transverseEnergy_transverseBandCovariance {μ : Measure X} {weight : X → ℝ} {amp : X → Fin 2 → ℂ}
    (henergy : ∀ i, Integrable (fun x => weight x * ‖amp x i‖ ^ 2) μ) :
    transverseEnergy (transverseBandCovariance μ weight amp) = ∫ x, weight x * ∑ i, ‖amp x i‖ ^ 2 ∂μ := by
  have hdiag (i : Fin 2) : (transverseBandCovariance μ weight amp i i).re = ∫ x, weight x * ‖amp x i‖ ^ 2 ∂μ := by
    have heq : (∫ x, (weight x : ℂ) * (amp x i * star (amp x i)) ∂μ) =
        ∫ x, ((weight x * ‖amp x i‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_mul]
    change (∫ x, (weight x : ℂ) * (amp x i * star (amp x i)) ∂μ).re = _
    rw [heq]
    exact congrArg Complex.re (integral_ofReal (𝕜 := ℂ) (f := fun x => weight x * ‖amp x i‖ ^ 2))
  rw [transverseEnergy, Matrix.trace_fin_two, Complex.add_re, hdiag 0, hdiag 1]
  simp only [Fin.sum_univ_two, mul_add, integral_add (henergy 0) (henergy 1)]

private theorem weighted_pair_le {w b r a E B M : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hE : w * a ^ 2 ≤ E) (hB : (w / b) * r ^ 2 ≤ B) (hbM : b ≤ M) :
    w * (r * a) ≤ Real.sqrt M * (Real.sqrt B * Real.sqrt E) := by
  have hB₀ : 0 ≤ (w / b) * r ^ 2 := by positivity
  have hE₀ : 0 ≤ w * a ^ 2 := by positivity
  have hs : (w * (r * a)) ^ 2 = ((w / b) * r ^ 2) * (w * a ^ 2) * b := by
    field_simp [hb.ne']
  calc
    _ = Real.sqrt (((w / b) * r ^ 2) * (w * a ^ 2) * b) := by
      rw [← hs, Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt (B * E * M) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul (mul_le_mul hB hE hE₀ (hB₀.trans hB)) hbM (by positivity)
        (mul_nonneg (hB₀.trans hB) (hE₀.trans hE))
    _ = _ := by rw [Real.sqrt_mul (mul_nonneg (hB₀.trans hB) (hE₀.trans hE)), Real.sqrt_mul (hB₀.trans hB), mul_comm]

private theorem memLp_sqrt_of_integrable {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) : MemLp (fun x => Real.sqrt (f x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2
  refine hf.congr (hf₀.mono fun x hx => ?_)
  change f x = ‖Real.sqrt (f x)‖ ^ 2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]

/-- An upper bound on the inhomogeneous frequency multiplier gives the
    half-derivative bound for both terms in each covariance entry. -/
theorem norm_transverseBandCovarianceSource_le {μ : Measure X} {weight speed : X → ℝ}
    {amp forcing : X → Fin 2 → ℂ} {M : ℝ}
    (hweight : ∀ᵐ x ∂μ, 0 ≤ weight x)
    (hupper : ∀ᵐ x ∂μ, weight x ≠ 0 → Real.sqrt (1 + speed x ^ 2) ≤ M)
    (hw : AEStronglyMeasurable weight μ) (ha : ∀ i, AEStronglyMeasurable (fun x => amp x i) μ)
    (hr : ∀ i, AEStronglyMeasurable (fun x => forcing x i) μ)
    (henergy : ∀ i, Integrable (fun x => weight x * ‖amp x i‖ ^ 2) μ)
    (hforcing : ∀ i, Integrable (fun x => (weight x / Real.sqrt (1 + speed x ^ 2)) * ‖forcing x i‖ ^ 2) μ)
    (i j : Fin 2) :
    ‖transverseBandCovarianceSource μ weight amp forcing i j‖ ≤
      2 * Real.sqrt M * transverseBandForcingNorm μ weight speed forcing *
        Real.sqrt (transverseEnergy (transverseBandCovariance μ weight amp)) := by
  let b (x : X) := Real.sqrt (1 + speed x ^ 2)
  let E (x : X) := weight x * ∑ k, ‖amp x k‖ ^ 2
  let B (x : X) := (weight x / b x) * ∑ k, ‖forcing x k‖ ^ 2
  let S (x : X) := (weight x : ℂ) * (forcing x i * star (amp x j) + amp x i * star (forcing x j))
  let c := 2 * Real.sqrt M
  have hE : Integrable E μ := by
    simpa only [E, Finset.mul_sum] using (integrable_finset_sum Finset.univ fun k _ => henergy k)
  have hB : Integrable B μ := by
    simpa only [B, b, Finset.mul_sum] using (integrable_finset_sum Finset.univ fun k _ => hforcing k)
  have hb₀ (x : X) : 0 < b x := Real.sqrt_pos.2 (by positivity)
  have hE₀ : ∀ᵐ x ∂μ, 0 ≤ E x := hweight.mono fun x hx =>
    mul_nonneg hx (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB₀ : ∀ᵐ x ∂μ, 0 ≤ B x := hweight.mono fun x hx =>
    mul_nonneg (div_nonneg hx (hb₀ x).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpoint : ∀ᵐ x ∂μ, ‖S x‖ ≤ c * (Real.sqrt (B x) * Real.sqrt (E x)) := by
    filter_upwards [hweight, hupper] with x hx hu
    by_cases hz : weight x = 0
    · simp [S, E, B, hz]
    have hpair (k l : Fin 2) : weight x * (‖forcing x k‖ * ‖amp x l‖) ≤
        Real.sqrt M * (Real.sqrt (B x) * Real.sqrt (E x)) := by
      apply weighted_pair_le hx (hb₀ x) (norm_nonneg _) (norm_nonneg _) _ _ (hu hz)
      · apply mul_le_mul_of_nonneg_left _ hx
        exact Finset.single_le_sum (fun p _ => sq_nonneg ‖amp x p‖) (Finset.mem_univ l)
      · apply mul_le_mul_of_nonneg_left _ (div_nonneg hx (hb₀ x).le)
        exact Finset.single_le_sum (fun p _ => sq_nonneg ‖forcing x p‖) (Finset.mem_univ k)
    calc
      ‖S x‖ ≤ weight x * (‖forcing x i‖ * ‖amp x j‖ + ‖amp x i‖ * ‖forcing x j‖) := by
        dsimp only [S]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
        apply mul_le_mul_of_nonneg_left _ hx
        simpa only [norm_mul, norm_star] using norm_add_le (forcing x i * star (amp x j)) (amp x i * star (forcing x j))
      _ = weight x * (‖forcing x i‖ * ‖amp x j‖) + weight x * (‖forcing x j‖ * ‖amp x i‖) := by ring
      _ ≤ c * (Real.sqrt (B x) * Real.sqrt (E x)) := by dsimp only [c]; linarith only [hpair i j, hpair j i]
  have hB₂ := memLp_sqrt_of_integrable hB hB₀
  have hE₂ := memLp_sqrt_of_integrable hE hE₀
  have hprod : Integrable (fun x => Real.sqrt (B x) * Real.sqrt (E x)) μ := hB₂.integrable_mul hE₂
  have hmeas : AEStronglyMeasurable S μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hw).mul
      (((hr i).mul (Complex.conjCLE.continuous.comp_aestronglyMeasurable (ha j))).add
        ((ha i).mul (Complex.conjCLE.continuous.comp_aestronglyMeasurable (hr j))))
  have hi := (hprod.const_mul c).mono' hmeas hpoint
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg (B x)) (Eventually.of_forall fun x => Real.sqrt_nonneg (E x))
    (by simpa using hB₂) (by simpa using hE₂)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hBs : (∫ x, Real.sqrt (B x) ^ 2 ∂μ) = ∫ x, B x ∂μ :=
    integral_congr_ae (hB₀.mono fun _ hx => Real.sq_sqrt hx)
  have hEs : (∫ x, Real.sqrt (E x) ^ 2 ∂μ) = ∫ x, E x ∂μ :=
    integral_congr_ae (hE₀.mono fun _ hx => Real.sq_sqrt hx)
  rw [hBs, hEs] at hcs
  change ‖∫ x, S x ∂μ‖ ≤ _
  calc
    _ ≤ ∫ x, ‖S x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, c * (Real.sqrt (B x) * Real.sqrt (E x)) ∂μ :=
      integral_mono_ae hi.norm (hprod.const_mul c) hpoint
    _ = c * ∫ x, Real.sqrt (B x) * Real.sqrt (E x) ∂μ := integral_const_mul _ _
    _ ≤ c * (Real.sqrt (∫ x, B x ∂μ) * Real.sqrt (∫ x, E x ∂μ)) :=
      mul_le_mul_of_nonneg_left hcs (by dsimp [c]; positivity)
    _ = _ := by rw [transverseEnergy_transverseBandCovariance henergy]; exact (mul_assoc _ _ _).symm

/-- The Galerkin packet inequality with the negative half-derivative norm
    of the external forcing in place of an entrywise covariance estimate. -/
theorem hasDerivWithinAt_transverseGalerkinInvariant_payment_of_forcingNorm [Fintype X] [MeasurableSingletonClass X]
    {weight speed : X → ℝ} {amp : ℝ → X → Fin 2 → ℂ} {forcing cone : X → Fin 2 → ℂ}
    {freq : ℝ → ℝ} {t : ℝ} {J : Set ℝ} {ν edge upper freqErr α ε δ : ℝ} {A : TransverseCovariance}
    (hweight : ∀ x, 0 ≤ weight x) (hband : ∀ x, weight x ≠ 0 → (edge * freq t) ^ 2 ≤ speed x ^ 2)
    (hupper : ∀ x, weight x ≠ 0 → Real.sqrt (1 + speed x ^ 2) ≤ upper * freq t)
    (hamp : ∀ x i, HasDerivWithinAt (fun s => amp s x i)
      ((-(A *ᵥ amp t x) - ((ν * speed x ^ 2 : ℝ) : ℂ) • amp t x + (forcing x + cone x)) i) J t)
    (hfreq : HasDerivWithinAt freq (freq t * A.trace.re + freqErr) J t)
    (hpos : 0 ≤ freq t) (hν : 0 < ν) (hedge : 0 < edge) (hδ : 0 < δ) (hu : 0 ≤ upper)
    (hfreqErr : freqErr ≤ α * freq t) (hε : 0 ≤ ε) (hcone : α + 2 * ε / δ ≤ (ν * edge ^ 2 / 2) * freq t ^ 2) :
    let C (s : ℝ) := transverseBandCovariance Measure.count weight (amp s)
    let Q := transverseBandCovarianceSource Measure.count weight (amp t) cone
    let ρ := transverseBandForcingNorm Measure.count weight speed forcing
    0 < transverseEnergy (C t) →
    δ ≤ transverseDet (normalizedTransverseCovariance (C t)) →
    (∀ i j, ‖Q i j‖ ≤ ε * transverseEnergy (C t)) →
    ∃ I', HasDerivWithinAt (fun s => affinePacketInvariant (freq s) (C s)) I' J t ∧
      I' + (ν * edge ^ 2) * freq t ^ 2 * affinePacketInvariant (freq t) (C t) ≤
        (4 * Real.sqrt upper / (Real.sqrt δ * Real.sqrt (Real.sqrt δ))) ^ 2 / (2 * (ν * edge ^ 2)) * ρ ^ 2 := by
  intro C Q ρ hE hpol hQ
  have hR (i j : Fin 2) : ‖transverseBandCovarianceSource Measure.count weight (amp t) forcing i j‖ ≤
      (2 * Real.sqrt upper) * Real.sqrt (freq t) * ρ * Real.sqrt (transverseEnergy (C t)) := by
    have h := norm_transverseBandCovarianceSource_le (μ := Measure.count) (amp := amp t) (forcing := forcing)
      (Eventually.of_forall hweight)
      (Eventually.of_forall hupper) (measurable_of_finite _).aestronglyMeasurable
      (fun _ => (measurable_of_finite _).aestronglyMeasurable) (fun _ => (measurable_of_finite _).aestronglyMeasurable)
      (fun _ => Integrable.of_finite) (fun _ => Integrable.of_finite) i j
    simpa only [Real.sqrt_mul hu, mul_assoc] using h
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have h := hasDerivWithinAt_transverseGalerkinInvariant_payment hweight hband hamp hfreq hpos hν hedge hδ
    hfreqErr hε hcone (mul_nonneg zero_le_two (Real.sqrt_nonneg upper)) hρ hE hpol hQ hR
  simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using h

theorem continuous_transverseBandForcingNorm_count [Fintype X] [MeasurableSingletonClass X]
    {weight : X → ℝ} {speed : ℝ → X → ℝ} {forcing : ℝ → X → Fin 2 → ℂ}
    (hspeed : ∀ x, Continuous fun t => speed t x) (hforcing : ∀ x i, Continuous fun t => forcing t x i) :
    Continuous fun t => transverseBandForcingNorm Measure.count weight (speed t) (forcing t) := by
  simp only [transverseBandForcingNorm, integral_count]
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum
  intro x _
  apply Continuous.mul
  · exact continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add ((hspeed x).pow 2)))
      (fun t => (Real.sqrt_pos.2 (by positivity : 0 < 1 + speed t x ^ 2)).ne')
  · exact continuous_finset_sum _ fun i _ => (hforcing x i).norm.pow 2

/-- The first-hit interval charges a fixed amount of external forcing when
    its initial packet value decays below half the terminal threshold. -/
theorem transverseGalerkin_firstHit_forcingNorm_payment [Fintype X] [MeasurableSingletonClass X]
    {weight : X → ℝ} {speed : ℝ → X → ℝ} {amp forcing cone : ℝ → X → Fin 2 → ℂ}
    {freq freqErr α ε : ℝ → ℝ} {A : ℝ → TransverseCovariance} {a b ν edge upper δ threshold L : ℝ}
    (hab : a ≤ b) (hν : 0 < ν) (hedge : 0 < edge) (hu : 0 < upper) (hδ : 0 < δ)
    (hweight : ∀ x, 0 ≤ weight x) (hfreq : Continuous freq) (hspeed : ∀ x, Continuous fun t => speed t x)
    (hforcing : ∀ x i, Continuous fun t => forcing t x i) (hpos : ∀ t ∈ Icc a b, 0 ≤ freq t)
    (hband : ∀ t ∈ Icc a b, ∀ x, weight x ≠ 0 → (edge * freq t) ^ 2 ≤ speed t x ^ 2)
    (hupper : ∀ t ∈ Icc a b, ∀ x, weight x ≠ 0 → Real.sqrt (1 + speed t x ^ 2) ≤ upper * freq t)
    (hamp : ∀ t ∈ Icc a b, ∀ x i, HasDerivWithinAt (fun s => amp s x i)
      ((-(A t *ᵥ amp t x) - ((ν * speed t x ^ 2 : ℝ) : ℂ) • amp t x + (forcing t x + cone t x)) i) (Icc a b) t)
    (hfreq' : ∀ t ∈ Icc a b, HasDerivWithinAt freq (freq t * (A t).trace.re + freqErr t) (Icc a b) t)
    (hfreqErr : ∀ t ∈ Icc a b, freqErr t ≤ α t * freq t) (hε : ∀ t ∈ Icc a b, 0 ≤ ε t)
    (hcone : ∀ t ∈ Icc a b, α t + 2 * ε t / δ ≤ (ν * edge ^ 2 / 2) * freq t ^ 2) :
    let C (t : ℝ) := transverseBandCovariance Measure.count weight (amp t)
    let Q (t : ℝ) := transverseBandCovarianceSource Measure.count weight (amp t) (cone t)
    let I (t : ℝ) := affinePacketInvariant (freq t) (C t)
    let ρ (t : ℝ) := transverseBandForcingNorm Measure.count weight (speed t) (forcing t)
    let K := (4 * Real.sqrt upper / (Real.sqrt δ * Real.sqrt (Real.sqrt δ))) ^ 2 / (2 * (ν * edge ^ 2))
    (∀ t ∈ Icc a b, 0 < transverseEnergy (C t)) →
    (∀ t ∈ Icc a b, δ ≤ transverseDet (normalizedTransverseCovariance (C t))) →
    (∀ t ∈ Icc a b, ∀ i j, ‖Q t i j‖ ≤ ε t * transverseEnergy (C t)) →
    threshold ≤ I b →
    L ≤ (∫ t in a..b, (ν * edge ^ 2) * freq t ^ 2) →
    Real.exp (-L) * I a ≤ threshold / 2 →
    threshold / (2 * K) ≤ ∫ t in a..b, Real.exp (-(∫ r in t..b, (ν * edge ^ 2) * freq r ^ 2)) * ρ t ^ 2 := by
  intro C Q I ρ K hE hpol hQ hhit hL hinherit
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hinit : 0 ≤ I a := mul_nonneg (hpos a (left_mem_Icc.mpr hab)) (Real.sqrt_nonneg _)
  refine affinePacketInvariant_firstHit_payment hab hfreq
    (continuous_transverseBandForcingNorm_count (weight := weight) hspeed hforcing) hK ?_ hinit hhit hL hinherit
  intro t ht
  exact hasDerivWithinAt_transverseGalerkinInvariant_payment_of_forcingNorm hweight (hband t ht) (hupper t ht)
    (hamp t ht) (hfreq' t ht) (hpos t ht) hν hedge hδ hu.le (hfreqErr t ht) (hε t ht) (hcone t ht)
    (hE t ht) (hpol t ht) (hQ t ht)

end NavierStokes
