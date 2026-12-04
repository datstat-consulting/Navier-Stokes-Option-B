import FourierMoments
import GalerkinLimit
import GalerkinSynthesis

/-!
# Uniform Fourier decay of the nonlinear and viscous terms

Rapidly decaying amplitude families retain that decay under the conservative
convolution and the Fourier multipliers in the momentum equation.
-/

open Set

namespace NavierStokes

def UniformFourierDecayOn {J E : Type*} [NormedAddCommGroup E]
    (I : Set J) (a : J → WaveVector → E) : Prop :=
  ∀ p : ℕ, ∃ K ≥ (0 : ℝ), ∀ t ∈ I, ∀ k, waveWeight p k * ‖a t k‖ ≤ K

theorem uniformFourierDecayOn_of_moments {J E : Type*} [NormedAddCommGroup E]
    {I : Set J} {a : J → WaveVector → E}
    (h : ∀ p : ℕ, ∃ K ≥ (0 : ℝ), ∀ t ∈ I, Summable (fun k => waveWeight p k * ‖a t k‖) ∧
      (∑' k, waveWeight p k * ‖a t k‖) ≤ K) : UniformFourierDecayOn I a := by
  intro p
  obtain ⟨K, hK, hm⟩ := h p
  exact ⟨K, hK, fun t ht k => ((hm t ht).1.le_tsum k fun j _ =>
    mul_nonneg (waveWeight_nonneg p j) (norm_nonneg _)).trans (hm t ht).2⟩

theorem UniformFourierDecayOn.summable_majorant {J E : Type*} [NormedAddCommGroup E]
    {I : Set J} {a : J → WaveVector → E} (h : UniformFourierDecayOn I a) (p : ℕ) :
    ∃ g : WaveVector → ℝ, Summable g ∧ (∀ k, 0 ≤ g k) ∧
      ∀ t ∈ I, ∀ k, waveWeight p k * ‖a t k‖ ≤ g k := by
  obtain ⟨K, hK, hm⟩ := h (p + 6)
  refine ⟨fun k => K * (waveWeight 6 k)⁻¹, summable_inv_waveWeight_six.mul_left K,
    fun k => mul_nonneg hK (inv_nonneg.mpr (waveWeight_nonneg 6 k)), fun t ht k => ?_⟩
  change waveWeight p k * ‖a t k‖ ≤ K * (waveWeight 6 k)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (waveWeight_pos 6 k)]
  calc
    _ = waveWeight (p + 6) k * ‖a t k‖ := by rw [waveWeight_add_exponent]; ring
    _ ≤ _ := hm t ht k

theorem UniformFourierDecayOn.uniform_mass {J : Type*} {I : Set J}
    {a : J → WaveVector → ComplexVelocity} (h : UniformFourierDecayOn I a) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ I, Summable (fun k => ‖a t k‖) ∧ fourierMass (a t) ≤ M := by
  obtain ⟨g, hg, hgn, hbound⟩ := h.summable_majorant 0
  refine ⟨∑' k, g k, tsum_nonneg hgn, fun t ht => ?_⟩
  have hc (k : WaveVector) : ‖a t k‖ ≤ g k := by simpa only [waveWeight, pow_zero, one_mul] using hbound t ht k
  have hn := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hc
  exact ⟨hn, hn.tsum_le_tsum hc hg⟩

theorem UniformFourierDecayOn.uniform_moment {J E : Type*} [NormedAddCommGroup E]
    {I : Set J} {a : J → WaveVector → E} (ha : UniformFourierDecayOn I a) (p : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ t ∈ I, Summable (fun k => waveWeight p k * ‖a t k‖) ∧
      (∑' k, waveWeight p k * ‖a t k‖) ≤ K := by
  obtain ⟨g, hg, hgn, hb⟩ := ha.summable_majorant p
  refine ⟨∑' k, g k, tsum_nonneg hgn, fun t ht => ?_⟩
  have hs := hg.of_nonneg_of_le (fun k => mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _)) (hb t ht)
  exact ⟨hs, hs.tsum_le_tsum (hb t ht) hg⟩

theorem UniformFourierDecayOn.of_multiplier_bound {J E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {I : Set J}
    {a : J → WaveVector → E} {b : J → WaveVector → F} (ha : UniformFourierDecayOn I a)
    {C : ℝ} (hC : 0 ≤ C) (m : ℕ)
    (hb : ∀ t ∈ I, ∀ k, ‖b t k‖ ≤ C * waveWeight m k * ‖a t k‖) : UniformFourierDecayOn I b := by
  intro p
  obtain ⟨A, hA, h⟩ := ha (p + m)
  refine ⟨C * A, mul_nonneg hC hA, fun t ht k => ?_⟩
  calc
    _ ≤ waveWeight p k * (C * waveWeight m k * ‖a t k‖) :=
      mul_le_mul_of_nonneg_left (hb t ht k) (waveWeight_nonneg p k)
    _ = C * (waveWeight (p + m) k * ‖a t k‖) := by rw [waveWeight_add_exponent]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h t ht k) hC

theorem UniformFourierDecayOn.sub {J E : Type*} [NormedAddCommGroup E] {I : Set J}
    {a b : J → WaveVector → E} (ha : UniformFourierDecayOn I a) (hb : UniformFourierDecayOn I b) :
    UniformFourierDecayOn I (fun t k => a t k - b t k) := by
  intro p
  obtain ⟨A, hA, h₁⟩ := ha p
  obtain ⟨B, hB, h₂⟩ := hb p
  refine ⟨A + B, add_nonneg hA hB, fun t ht k => ?_⟩
  calc
    _ ≤ waveWeight p k * (‖a t k‖ + ‖b t k‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (waveWeight_nonneg p k)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (h₁ t ht k) (h₂ t ht k)

theorem UniformFourierDecayOn.add {J E : Type*} [NormedAddCommGroup E] {I : Set J}
    {a b : J → WaveVector → E} (ha : UniformFourierDecayOn I a) (hb : UniformFourierDecayOn I b) :
    UniformFourierDecayOn I (fun t k => a t k + b t k) := by
  intro p
  obtain ⟨A, hA, h₁⟩ := ha p
  obtain ⟨B, hB, h₂⟩ := hb p
  refine ⟨A + B, add_nonneg hA hB, fun t ht k => ?_⟩
  calc
    _ ≤ waveWeight p k * (‖a t k‖ + ‖b t k‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (waveWeight_nonneg p k)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (h₁ t ht k) (h₂ t ht k)

/-- The coefficient of the conservative quadratic term before Leray projection. -/
noncomputable def fullConvection (a b : WaveVector → ComplexVelocity) (k : WaveVector) : ComplexVelocity :=
  frequencyUnit • ∑' l, convectionSummand k a b l

theorem fullProjectedConvection_eq_leray (a b : WaveVector → ComplexVelocity) (k : WaveVector) :
    fullProjectedConvection a b k = lerayMode k (fullConvection a b k) := rfl

private noncomputable def absoluteConvolution (a b : WaveVector → ComplexVelocity) (k : WaveVector) : ℝ :=
  ∑' l, ‖a l‖ * ‖b (k - l)‖

private theorem summable_absoluteConvolution_terms {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖)) (k : WaveVector) :
    Summable (fun l => ‖a l‖ * ‖b (k - l)‖) :=
  (ha.mul_right (fourierMass b)).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun l => mul_le_mul_of_nonneg_left (norm_le_fourierMass hb (k - l)) (norm_nonneg _))

private theorem norm_fullConvection_le_absoluteConvolution {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖)) (k : WaveVector) :
    ‖fullConvection a b k‖ ≤ (2 * Real.pi) * (3 * Real.sqrt (waveLengthSq k)) * absoluteConvolution a b k := by
  have hnorm := summable_norm_convectionSummand ha hb k
  have hprod := summable_absoluteConvolution_terms ha hb k
  rw [fullConvection, norm_smul, norm_frequencyUnit, mul_assoc (2 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  rw [absoluteConvolution, ← hprod.tsum_mul_left]
  refine hnorm.tsum_le_tsum (fun l => ?_) (hprod.mul_left _)
  rw [convectionSummand, norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_waveDot_le k (a l)) (norm_nonneg _)

/-- A scalar output multiplier that bounds the conservative derivative controls the
    sum on any finite output block by the two full Fourier masses. -/
theorem sum_norm_smul_fullProjectedConvection_le {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖))
    (P : Finset WaveVector) (m : WaveVector → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ k ∈ P, |m k| * (2 * Real.pi * Real.sqrt (waveLengthSq k)) ≤ C) :
    (∑ k ∈ P, ‖m k • fullProjectedConvection a b k‖) ≤ 12 * C * (fourierMass a * fourierMass b) := by
  let f (k l : WaveVector) := ‖a l‖ * ‖b (k - l)‖
  have hrow (l : WaveVector) : (∑ k ∈ P, f k l) ≤ ‖a l‖ * fourierMass b := by
    have he : Summable (fun k => ‖b (k - l)‖) :=
      ((Equiv.subRight l).summable_iff (f := fun k => ‖b k‖)).mpr hb
    have hshift : (∑' k, ‖b (k - l)‖) = fourierMass b :=
      (Equiv.subRight l).tsum_eq (fun k => ‖b k‖)
    have hle := he.sum_le_tsum P (fun k _ => norm_nonneg (b (k - l)))
    rw [hshift] at hle
    change (∑ k ∈ P, ‖a l‖ * ‖b (k - l)‖) ≤ ‖a l‖ * fourierMass b
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hdom := ha.mul_right (fourierMass b)
  have hsum : Summable (fun l => ∑ k ∈ P, f k l) :=
    hdom.of_nonneg_of_le (fun l => Finset.sum_nonneg fun k _ =>
      mul_nonneg (norm_nonneg (a l)) (norm_nonneg (b (k - l)))) hrow
  have hab : (∑ k ∈ P, absoluteConvolution a b k) ≤ fourierMass a * fourierMass b := by
    change (∑ k ∈ P, ∑' l, f k l) ≤ _
    rw [← Summable.tsum_finsetSum (s := P) (f := f) (fun k _ => summable_absoluteConvolution_terms ha hb k)]
    change (∑' l, ∑ k ∈ P, f k l) ≤ (∑' l, ‖a l‖) * fourierMass b
    rw [← ha.tsum_mul_right]
    exact hsum.tsum_le_tsum hrow hdom
  calc
    _ ≤ ∑ k ∈ P, (12 * C) * absoluteConvolution a b k := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [norm_real_smul_complexVelocity, fullProjectedConvection_eq_leray]
      have hnonneg : 0 ≤ absoluteConvolution a b k :=
        tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc
        _ ≤ |m k| * (4 * ‖fullConvection a b k‖) :=
          mul_le_mul_of_nonneg_left (norm_lerayMode_le k _) (abs_nonneg _)
        _ ≤ |m k| * (4 * ((2 * Real.pi) * (3 * Real.sqrt (waveLengthSq k)) * absoluteConvolution a b k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_fullConvection_le_absoluteConvolution ha hb k) (by norm_num))
            (abs_nonneg _)
        _ = (12 * (|m k| * (2 * Real.pi * Real.sqrt (waveLengthSq k)))) * absoluteConvolution a b k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm k hk) (by norm_num)) hnonneg
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hab (mul_nonneg (by norm_num) hC)

private theorem weighted_absoluteConvolution_le {a b : WaveVector → ComplexVelocity} {A B : ℝ}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖)) (p : ℕ)
    (hA : ∀ l, waveWeight p l * ‖a l‖ ≤ A) (hB : ∀ l, waveWeight p l * ‖b l‖ ≤ B) (k : WaveVector) :
    waveWeight p k * absoluteConvolution a b k ≤
      (2 : ℝ) ^ p * (A * fourierMass b + fourierMass a * B) := by
  have hshift : Summable (fun l => ‖b (k - l)‖) :=
    ((Equiv.subLeft k).summable_iff (f := fun l => ‖b l‖)).mpr hb
  have hshift_sum : (∑' l, ‖b (k - l)‖) = fourierMass b := (Equiv.subLeft k).tsum_eq (fun l => ‖b l‖)
  have hprod := summable_absoluteConvolution_terms ha hb k
  have hsum := (hshift.mul_left A).add (ha.mul_right B)
  rw [absoluteConvolution, ← hprod.tsum_mul_left]
  calc
    _ ≤ ∑' l, (2 : ℝ) ^ p * (A * ‖b (k - l)‖ + ‖a l‖ * B) := by
      refine (hprod.mul_left _).tsum_le_tsum (fun l => ?_) (hsum.mul_left _)
      have hw := waveWeight_add_le p l (k - l)
      rw [show l + (k - l) = k by abel] at hw
      calc
        _ ≤ (2 : ℝ) ^ p * (waveWeight p l + waveWeight p (k - l)) * (‖a l‖ * ‖b (k - l)‖) :=
          mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (2 : ℝ) ^ p * ((waveWeight p l * ‖a l‖) * ‖b (k - l)‖ +
            ‖a l‖ * (waveWeight p (k - l) * ‖b (k - l)‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (hA l) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hB (k - l)) (norm_nonneg _))) (by positivity)
    _ = _ := by
      rw [hsum.tsum_mul_left, (hshift.mul_left A).tsum_add (ha.mul_right B), hshift.tsum_mul_left,
        ha.tsum_mul_right, hshift_sum]
      rfl

theorem waveLengthSq_le_waveSize_sq (k : WaveVector) : waveLengthSq k ≤ 3 * waveSize k ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin 3, waveSize k ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Finset.single_le_sum (fun j _ => abs_nonneg (k j : ℝ)) (Finset.mem_univ i)) 2
    _ = _ := by simp [nsmul_eq_mul]

private theorem sqrt_waveLengthSq_le_two_waveWeight (k : WaveVector) :
    Real.sqrt (waveLengthSq k) ≤ 2 * waveWeight 1 k := by
  rw [← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (waveWeight_nonneg 1 k))]
  apply Real.sqrt_le_sqrt
  simp only [waveWeight, pow_one]
  nlinarith [waveLengthSq_le_waveSize_sq k, waveSize_nonneg k, sq_nonneg (waveSize k)]

theorem UniformFourierDecayOn.fullConvection {J : Type*} {I : Set J}
    {a b : J → WaveVector → ComplexVelocity} (ha : UniformFourierDecayOn I a) (hb : UniformFourierDecayOn I b) :
    UniformFourierDecayOn I (fun t => fullConvection (a t) (b t)) := by
  obtain ⟨A₀, hA₀, ha₀⟩ := ha.uniform_mass
  obtain ⟨B₀, hB₀, hb₀⟩ := hb.uniform_mass
  intro p
  obtain ⟨A, hA, ha₁⟩ := ha (p + 1)
  obtain ⟨B, hB, hb₁⟩ := hb (p + 1)
  refine ⟨12 * Real.pi * ((2 : ℝ) ^ (p + 1) * (A * B₀ + A₀ * B)), by positivity, fun t ht k => ?_⟩
  let Q := absoluteConvolution (a t) (b t) k
  have hQ : 0 ≤ Q := tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h₁ := norm_fullConvection_le_absoluteConvolution (ha₀ t ht).1 (hb₀ t ht).1 k
  have h₂ := weighted_absoluteConvolution_le (ha₀ t ht).1 (hb₀ t ht).1 (p + 1) (ha₁ t ht) (hb₁ t ht) k
  calc
    _ ≤ waveWeight p k * ((2 * Real.pi) * (3 * Real.sqrt (waveLengthSq k)) * Q) :=
      mul_le_mul_of_nonneg_left h₁ (waveWeight_nonneg p k)
    _ = (12 * Real.pi) * (waveWeight p k * (Real.sqrt (waveLengthSq k) / 2) * Q) := by ring
    _ ≤ (12 * Real.pi) * (waveWeight p k * waveWeight 1 k * Q) := by
      have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        ((sqrt_waveLengthSq_le_two_waveWeight k).trans_eq (mul_comm _ _))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (waveWeight_nonneg p k)) hQ) (by positivity)
    _ ≤ (12 * Real.pi) * ((2 : ℝ) ^ (p + 1) * (A * fourierMass (b t) + fourierMass (a t) * B)) := by
      rw [← waveWeight_add_exponent]
      exact mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hb₀ t ht).2 hA) (mul_le_mul_of_nonneg_right (ha₀ t ht).2 hB))
      (by positivity)) (by positivity)

theorem UniformFourierDecayOn.fullProjectedConvection {J : Type*} {I : Set J}
    {a b : J → WaveVector → ComplexVelocity} (ha : UniformFourierDecayOn I a) (hb : UniformFourierDecayOn I b) :
    UniformFourierDecayOn I (fun t => fullProjectedConvection (a t) (b t)) := by
  refine (ha.fullConvection hb).of_multiplier_bound (by norm_num : (0 : ℝ) ≤ 4) 0 (fun t _ k => ?_)
  simpa only [fullProjectedConvection_eq_leray, waveWeight, pow_zero, mul_one] using
    norm_lerayMode_le k (NavierStokes.fullConvection (a t) (b t) k)

theorem UniformFourierDecayOn.fourierRhs {J : Type*} {I : Set J} {a : J → WaveVector → ComplexVelocity}
    (ha : UniformFourierDecayOn I a) {ν : ℝ} (hν : 0 ≤ ν) :
    UniformFourierDecayOn I (fun t => fourierRhs ν (a t)) := by
  have hn : UniformFourierDecayOn I (fun t k => -NavierStokes.fullProjectedConvection (a t) (a t) k) :=
    (ha.fullProjectedConvection ha).of_multiplier_bound zero_le_one 0 (fun _ _ _ => by simp [waveWeight])
  have hv : UniformFourierDecayOn I (fun t k => (viscousRate ν k : ℂ) • a t k) := by
    have hC : 0 ≤ 3 * (ν * (2 * Real.pi) ^ 2) := by positivity
    refine ha.of_multiplier_bound hC 2 (fun t _ k => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (viscousRate_nonneg hν k)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hk : waveLengthSq k ≤ 3 * waveWeight 2 k :=
      (waveLengthSq_le_waveSize_sq k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (waveSize_nonneg k) (le_add_of_nonneg_left zero_le_one) 2) (by norm_num))
    calc
      viscousRate ν k = (ν * (2 * Real.pi) ^ 2) * waveLengthSq k := by unfold viscousRate; ring
      _ ≤ (ν * (2 * Real.pi) ^ 2) * (3 * waveWeight 2 k) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by ring
  exact hn.sub hv

private theorem one_le_waveLengthSq {k : WaveVector} (hk : k ≠ 0) : 1 ≤ waveLengthSq k := by
  have hi : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨i, hi⟩ := hi
  have h1 : (1 : ℤ) ≤ |k i| := by
    have hn : |k i| ≠ 0 := fun h => hi (abs_eq_zero.mp h)
    have hp := abs_nonneg (k i)
    omega
  have hc : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast h1
  have hs : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    rw [← sq_abs, ← one_pow 2]
    exact pow_le_pow_left₀ zero_le_one hc 2
  exact hs.trans (Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i))

theorem norm_pressureMode_le (k : WaveVector) (N : ComplexVelocity) :
    ‖pressureMode k N‖ ≤ (3 / (2 * Real.pi)) * ‖N‖ := by
  by_cases hk : k = 0
  · subst k
    simp [pressureMode]
    positivity
  have hq := one_le_waveLengthSq hk
  have hqpos : 0 < waveLengthSq k := waveLengthSq_pos hk
  have hs : 1 ≤ Real.sqrt (waveLengthSq k) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
  have hb : Real.sqrt (waveLengthSq k) ≤ waveLengthSq k := by
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (waveLengthSq k))
    simpa only [one_mul, ← sq, Real.sq_sqrt hqpos.le] using h
  rw [pressureMode, norm_div, norm_neg, norm_mul, norm_frequencyUnit, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hqpos, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 3 * Real.sqrt (waveLengthSq k) * ‖N‖ := norm_waveDot_le k N
    _ ≤ 3 * waveLengthSq k * ‖N‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num)) (norm_nonneg _)
    _ = _ := by field_simp [Real.pi_pos.ne']

noncomputable def fourierPressure (a : WaveVector → ComplexVelocity) (k : WaveVector) : ℂ :=
  pressureMode k (fullConvection a a k)

theorem UniformFourierDecayOn.fourierPressure {J : Type*} {I : Set J} {a : J → WaveVector → ComplexVelocity}
    (ha : UniformFourierDecayOn I a) : UniformFourierDecayOn I (fun t => fourierPressure (a t)) := by
  refine (ha.fullConvection ha).of_multiplier_bound (by positivity : 0 ≤ 3 / (2 * Real.pi)) 0 (fun t _ k => ?_)
  simpa only [fourierPressure, waveWeight, pow_zero, mul_one] using
    norm_pressureMode_le k (NavierStokes.fullConvection (a t) (a t) k)

theorem UniformFourierDecayOn.convectionSummand_majorant {J : Type*} {I : Set J}
    {a b : J → WaveVector → ComplexVelocity} (ha : UniformFourierDecayOn I a) (hb : UniformFourierDecayOn I b)
    (k : WaveVector) : ∃ g : WaveVector → ℝ, Summable g ∧
      ∀ t ∈ I, ∀ l, ‖convectionSummand k (a t) (b t) l‖ ≤ g l := by
  obtain ⟨g, hg, hgn, hA⟩ := ha.summable_majorant 0
  obtain ⟨B, hB, hBound⟩ := hb.uniform_mass
  refine ⟨fun l => (3 * Real.sqrt (waveLengthSq k) * B) * g l, hg.mul_left _, fun t ht l => ?_⟩
  have h : ‖a t l‖ ≤ g l := by simpa only [waveWeight, pow_zero, one_mul] using hA t ht l
  have hn := (norm_le_fourierMass (hBound t ht).1 (k - l)).trans (hBound t ht).2
  rw [convectionSummand, norm_smul]
  calc
    _ ≤ (3 * Real.sqrt (waveLengthSq k) * g l) * B := mul_le_mul
      ((norm_waveDot_le k (a t l)).trans (mul_le_mul_of_nonneg_left h (by positivity))) hn (norm_nonneg _)
      (mul_nonneg (by positivity) (hgn l))
    _ = _ := by ring

theorem continuousOn_convectionSummand {J : Type*} [TopologicalSpace J] {I : Set J}
    {a b : J → WaveVector → ComplexVelocity}
    (hca : ∀ l, ContinuousOn (fun t => a t l) I) (hcb : ∀ l, ContinuousOn (fun t => b t l) I)
    (k l : WaveVector) : ContinuousOn (fun t => convectionSummand k (a t) (b t) l) I := by
  have hdot : ContinuousOn (fun t => waveDot k (a t l)) I := by
    simpa only [Function.comp_apply, waveDotCLM_apply] using
      (waveDotCLM k).continuous.comp_continuousOn (hca l)
  exact hdot.smul (hcb (k - l))

theorem continuousOn_fullConvection {J : Type*} [TopologicalSpace J] {I : Set J}
    {a b : J → WaveVector → ComplexVelocity} (ha : UniformFourierDecayOn I a) (hb : UniformFourierDecayOn I b)
    (hca : ∀ l, ContinuousOn (fun t => a t l) I) (hcb : ∀ l, ContinuousOn (fun t => b t l) I)
    (k : WaveVector) : ContinuousOn (fun t => fullConvection (a t) (b t) k) I := by
  obtain ⟨g, hg, h⟩ := ha.convectionSummand_majorant hb k
  change ContinuousOn (fun t => frequencyUnit • ∑' l, convectionSummand k (a t) (b t) l) I
  apply ContinuousOn.const_smul
  exact continuousOn_tsum (continuousOn_convectionSummand hca hcb k) hg (fun l t ht => h t ht l)

theorem continuousOn_fourierRhs {J : Type*} [TopologicalSpace J] {I : Set J}
    {a : J → WaveVector → ComplexVelocity} (ha : UniformFourierDecayOn I a)
    (hc : ∀ l, ContinuousOn (fun t => a t l) I) (ν : ℝ) (k : WaveVector) :
    ContinuousOn (fun t => fourierRhs ν (a t) k) I := by
  have h := (smooth_lerayMode k).continuous.comp_continuousOn (continuousOn_fullConvection ha ha hc hc k)
  exact h.neg.sub ((hc k).const_smul (viscousRate ν k : ℂ))

theorem continuousOn_fourierPressure {J : Type*} [TopologicalSpace J] {I : Set J}
    {a : J → WaveVector → ComplexVelocity} (ha : UniformFourierDecayOn I a)
    (hc : ∀ l, ContinuousOn (fun t => a t l) I) (k : WaveVector) :
    ContinuousOn (fun t => fourierPressure (a t) k) I := by
  have h : ContinuousOn (fun t => waveDot k (fullConvection (a t) (a t) k)) I := by
    simpa only [Function.comp_apply, waveDotCLM_apply] using
      (waveDotCLM k).continuous.comp_continuousOn (continuousOn_fullConvection ha ha hc hc k)
  exact h.neg.div_const (frequencyUnit * (waveLengthSq k : ℂ))

end NavierStokes
