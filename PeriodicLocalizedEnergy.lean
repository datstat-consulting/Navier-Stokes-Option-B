import RecurrentFourierFrontier

/-!
# Static localization and the periodic mode energy equation

A static anti-Wick operator differentiates through the quadratic energy.
Skew symmetry of the spatial derivatives gives the localized dissipation
and the exact diffusion commutator with that operator.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

section StaticEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasDerivWithinAt_static_quadratic_half (Q : H →L[ℂ] H) (hQ : Q.adjoint = Q)
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {u : ℝ → H} {v : H} {J : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u v J t) :
    HasDerivWithinAt (fun s => (⟪Q (u s), u s⟫_ℂ).re / 2) (⟪Q v, u t⟫_ℂ).re J t := by
  have huQ : HasDerivWithinAt (fun s => Q (u s)) (Q v) J t :=
    (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
  have hp := HasDerivWithinAt.inner ℂ huQ hu
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hp
  have hh := hr.div_const (2 : ℝ)
  have hcross := Q.adjoint_inner_left v (u t)
  rw [hQ] at hcross
  have he : (⟪Q (u t), v⟫_ℂ).re = (⟪Q v, u t⟫_ℂ).re :=
    (congrArg Complex.re hcross).trans (inner_re_symm (𝕜 := ℂ) (u t) (Q v))
  convert hh using 1
  change (⟪Q v, u t⟫_ℂ).re = (⟪Q (u t), v⟫_ℂ + ⟪Q v, u t⟫_ℂ).re / 2
  rw [Complex.add_re, he]
  ring

/-- The diffusion commutator in the exact localized energy identity. -/
theorem re_inner_static_diffusion (Q D : H →L[ℂ] H) (hQ : Q.adjoint = Q)
    (hD : ∀ f g, ⟪D f, g⟫_ℂ = -⟪f, D g⟫_ℂ) (f : H) :
    (⟪Q (D (D f)), f⟫_ℂ).re =
      -(⟪Q (D f), D f⟫_ℂ).re - (⟪D (Q f) - Q (D f), D f⟫_ℂ).re := by
  have hcross := Q.adjoint_inner_right (D (D f)) f
  rw [hQ, hD (D f) (Q f)] at hcross
  have h := congrArg Complex.re hcross.symm
  have he : (⟪D f, D (Q f)⟫_ℂ).re = (⟪D (Q f), D f⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) (D f) (D (Q f))
  rw [Complex.neg_re, he] at h
  rw [h, inner_sub_left, Complex.sub_re]
  ring

theorem hasDerivWithinAt_static_localized_energy {ι : Type*} [Fintype ι]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = Q) (D : ι → H →L[ℂ] H)
    (hD : ∀ i f g, ⟪D i f, g⟫_ℂ = -⟪f, D i g⟫_ℂ)
    {u : ℝ → H} {B : H} {ν t : ℝ} {J : Set ℝ}
    (hu : HasDerivWithinAt u ((ν : ℂ) • (∑ i, D i (D i (u t))) - B) J t) :
    HasDerivWithinAt (fun s => (⟪Q (u s), u s⟫_ℂ).re / 2)
      (-ν * (∑ i, (⟪Q (D i (u t)), D i (u t)⟫_ℂ).re) -
        ν * (∑ i, (⟪D i (Q (u t)) - Q (D i (u t)), D i (u t)⟫_ℂ).re) -
        (⟪Q B, u t⟫_ℂ).re) J t := by
  have hs := hasDerivWithinAt_static_quadratic_half Q hQ hu
  have hre (f : ι → ℂ) : (∑ j, f j).re = ∑ j, (f j).re :=
    map_sum Complex.reCLM f Finset.univ
  convert hs using 1
  simp only [map_sub, map_smul, map_sum, inner_sub_left, inner_smul_left, Complex.conj_ofReal, sum_inner,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
  simp_rw [fun i => re_inner_static_diffusion Q (D i) hQ (hD i) (u t)]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, inner_sub_left, Complex.sub_re]
  ring

end StaticEnergy

theorem periodicSignalL2_isScalarTower : IsScalarTower ℝ ℂ PeriodicSignalL2 where
  smul_assoc r c f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (r • c) f, Lp.coeFn_smul r (c • f), Lp.coeFn_smul c f] with x h₁ h₂ h₃
    rw [h₁, h₂]
    change (r • c) • f x = r • (c • f) x
    rw [h₃]
    exact smul_assoc r c (f x)

attribute [local instance] periodicSignalL2_isScalarTower

/-- A spatial derivative restricted to a finite Fourier band. Outside the
    band the multiplier is zero. -/
noncomputable def periodicSpectralDerivative (S : Finset WaveVector) (j : Fin 3) :
    PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  ∑ n ∈ S, (frequencyUnit * (n j : ℂ)) • (periodicModeFunctional n).smulRight (UnitAddTorus.mFourierBasis n)

theorem periodicSpectralDerivative_apply (S : Finset WaveVector) (j : Fin 3) (f : PeriodicSignalL2) :
    periodicSpectralDerivative S j f =
      periodicModeSynthesis S (fun n => (frequencyUnit * (n j : ℂ)) * UnitAddTorus.mFourierCoeff f n) := by
  simp only [periodicSpectralDerivative, periodicModeSynthesis, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, periodicModeFunctional_apply, mul_smul]

theorem periodicSpectralDerivative_skew (S : Finset WaveVector) (j : Fin 3) (f g : PeriodicSignalL2) :
    ⟪periodicSpectralDerivative S j f, g⟫_ℂ = -⟪f, periodicSpectralDerivative S j g⟫_ℂ := by
  simp only [periodicSpectralDerivative_apply, periodicModeSynthesis, sum_inner, inner_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have hn : (starRingEnd ℂ) (frequencyUnit * (n j : ℂ)) = -(frequencyUnit * (n j : ℂ)) := by
    have h₂ : (starRingEnd ℂ) (2 : ℂ) = 2 := by exact_mod_cast Complex.conj_ofReal (2 : ℝ)
    simp [frequencyUnit, h₂, mul_neg, neg_mul]
  have hf : ⟪f, UnitAddTorus.mFourierBasis n⟫_ℂ = (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff f n) := by
    rw [mFourierCoeff_eq_inner_basis, inner_conj_symm]
  rw [inner_smul_left, inner_smul_right, hf, map_mul (starRingEnd ℂ), hn, ← mFourierCoeff_eq_inner_basis]
  ring

theorem periodicSpectralDerivative_synthesis (S : Finset WaveVector) (j : Fin 3) (c : WaveVector → ℂ) :
    periodicSpectralDerivative S j (periodicModeSynthesis S c) =
      periodicModeSynthesis S (fun n => (frequencyUnit * (n j : ℂ)) * c n) := by
  rw [periodicSpectralDerivative_apply]
  unfold periodicModeSynthesis
  apply Finset.sum_congr rfl
  intro n hn
  change (((frequencyUnit * (n j : ℂ)) * UnitAddTorus.mFourierCoeff (periodicModeSynthesis S c) n) •
    UnitAddTorus.mFourierBasis n) = _
  rw [mFourierCoeff_periodicModeSynthesis, if_pos hn]

/-- The diffusion commutator multiplies each finite Fourier matrix entry by
    the difference of its output and input spatial frequencies. -/
theorem mFourierCoeff_periodicSpectralDerivative_commutator_synthesis (S : Finset WaveVector) (j : Fin 3)
    (Q : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (c : WaveVector → ℂ) {n : WaveVector} (hn : n ∈ S) :
    let F := periodicModeSynthesis S c
    let D := periodicSpectralDerivative S j
    UnitAddTorus.mFourierCoeff (D (Q F) - Q (D F)) n =
      ∑ m ∈ S, frequencyUnit * ((n j : ℂ) - (m j : ℂ)) * c m *
        UnitAddTorus.mFourierCoeff (Q (UnitAddTorus.mFourierBasis m)) n := by
  intro F D
  have hD (f : PeriodicSignalL2) : UnitAddTorus.mFourierCoeff (D f) n =
      (frequencyUnit * (n j : ℂ)) * UnitAddTorus.mFourierCoeff f n := by
    change UnitAddTorus.mFourierCoeff (periodicSpectralDerivative S j f) n = _
    rw [periodicSpectralDerivative_apply, mFourierCoeff_periodicModeSynthesis, if_pos hn]
  have hQ (d : WaveVector → ℂ) : UnitAddTorus.mFourierCoeff (Q (periodicModeSynthesis S d)) n =
      ∑ m ∈ S, d m * UnitAddTorus.mFourierCoeff (Q (UnitAddTorus.mFourierBasis m)) n := by
    change periodicModeFunctional n (Q (periodicModeSynthesis S d)) = _
    simp only [periodicModeSynthesis, map_sum, map_smul, smul_eq_mul, periodicModeFunctional_apply]
  change periodicModeFunctional n (D (Q F) - Q (D F)) = _
  rw [map_sub]
  simp only [periodicModeFunctional_apply, hD]
  have hDF : D F = periodicModeSynthesis S (fun m => (frequencyUnit * (m j : ℂ)) * c m) :=
    periodicSpectralDerivative_synthesis S j c
  rw [hDF, show F = periodicModeSynthesis S c from rfl, hQ, hQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

private theorem frequencyUnit_sq : frequencyUnit ^ 2 = -(((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  rw [frequencyUnit, mul_pow, Complex.I_sq, mul_neg, mul_one, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem periodicSpectralLaplacian_synthesis (S : Finset WaveVector) (c : WaveVector → ℂ) :
    (∑ j : Fin 3, periodicSpectralDerivative S j (periodicSpectralDerivative S j (periodicModeSynthesis S c))) =
      periodicModeSynthesis S (fun n => -((((2 * Real.pi) ^ 2 * waveLengthSq n : ℝ) : ℂ)) * c n) := by
  simp only [periodicSpectralDerivative_synthesis]
  unfold periodicModeSynthesis
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.sum_smul]
  congr 1
  have hterm (j : Fin 3) : (frequencyUnit * (n j : ℂ)) * ((frequencyUnit * (n j : ℂ)) * c n) =
      (frequencyUnit ^ 2 * (n j : ℂ) ^ 2) * c n := by ring
  simp only [hterm, ← Finset.sum_mul, ← Finset.mul_sum, frequencyUnit_sq,
    waveLengthSq, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_intCast]
  ring

private theorem hasDerivWithinAt_periodicModeSynthesis (S : Finset WaveVector)
    {c : ℝ → WaveVector → ℂ} {v : WaveVector → ℂ} {t : ℝ} {J : Set ℝ}
    (h : ∀ n ∈ S, HasDerivWithinAt (fun s => c s n) (v n) J t) :
    HasDerivWithinAt (fun s => periodicModeSynthesis S (c s)) (periodicModeSynthesis S v) J t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [periodicModeSynthesis, Finset.sum_empty] using hasDerivWithinAt_const t J (0 : PeriodicSignalL2)
  | insert n S hn ih =>
    have h₁ := (h n (Finset.mem_insert_self n S)).smul_const (UnitAddTorus.mFourierBasis n)
    have h₂ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simpa only [periodicModeSynthesis, Finset.sum_insert hn] using h₁.add h₂

/-- The actual smooth periodic solution satisfies the static localized energy
    identity on each finite band, with its full projected convection. -/
theorem SolvesOn.hasDerivWithinAt_static_fourier_energy {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity}
    {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (ht : t ∈ Ico 0 T)
    (S : Finset WaveVector) (Q : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (hQ : Q.adjoint = Q) (i : Fin 3) :
    let c (s : ℝ) := velocityFourierCoeff (fun x => u (x, s))
    let F (s : ℝ) := periodicModeSynthesis S (fun n => c s n i)
    let D := periodicSpectralDerivative S
    let B := periodicModeSynthesis S (fun n => fullProjectedConvection (c t) (c t) n i)
    HasDerivWithinAt (fun s => (⟪Q (F s), F s⟫_ℂ).re / 2)
      (-ν * (∑ j, (⟪Q (D j (F t)), D j (F t)⟫_ℂ).re) -
        ν * (∑ j, (⟪D j (Q (F t)) - Q (D j (F t)), D j (F t)⟫_ℂ).re) -
        (⟪Q B, F t⟫_ℂ).re) (Ici t) t := by
  intro c F D B
  apply hasDerivWithinAt_static_localized_energy Q hQ D (periodicSpectralDerivative_skew S)
  have hc (n : WaveVector) : HasDerivWithinAt (fun s => c s n i) (fourierRhs ν (c t) n i) (Ici t) t := by
    let E : ComplexVelocity →L[ℝ] ℂ := ContinuousLinearMap.proj i
    exact E.hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt_velocityFourierCoeff hν ht n)
  have hs := hasDerivWithinAt_periodicModeSynthesis S (fun n _ => hc n)
  have he : periodicModeSynthesis S (fun n => fourierRhs ν (c t) n i) =
      (ν : ℂ) • (∑ j, D j (D j (F t))) - B := by
    change _ = (ν : ℂ) • (∑ j, periodicSpectralDerivative S j
      (periodicSpectralDerivative S j (periodicModeSynthesis S (fun n => c t n i)))) - B
    rw [periodicSpectralLaplacian_synthesis]
    simp only [B, periodicModeSynthesis, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← mul_smul, ← sub_smul]
    congr 1
    simp only [fourierRhs, viscousRate, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  rw [he] at hs
  exact hs

private theorem adjoint_eq_static_extension {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : K →L[ℂ] E) (A : K →L[ℂ] K) (hA : A.adjoint = A) :
    (J.comp (A.comp J.adjoint)).adjoint = J.comp (A.comp J.adjoint) := by
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    hA, ContinuousLinearMap.comp_assoc]

/-- The periodic mask acts on the ambient velocity space by extending the
    mean-zero operator by zero on the constants. -/
noncomputable def periodicAmbientAntiWick (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  let J := periodicMeanZero.subtypeL
  let Jstar := @ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicSignalL2 _ _ _ _ _
    periodicMeanZeroComplete _ J
  J.comp ((periodicMultiscaleAntiWick g S p hg hp a ha ha₁).comp Jstar)

theorem periodicAmbientAntiWick_adjoint_eq (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    (periodicAmbientAntiWick g S p hg hp a ha ha₁).adjoint = periodicAmbientAntiWick g S p hg hp a ha ha₁ := by
  exact @adjoint_eq_static_extension PeriodicSignalL2 PeriodicMeanZeroL2 _ _ _ _ _ periodicMeanZeroComplete
    periodicMeanZero.subtypeL (periodicMultiscaleAntiWick g S p hg hp a ha ha₁)
    (@antiWick_adjoint_eq PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
      (periodicMultiscaleIsometry g S p hg hp) a ha ha₁)

theorem periodicAmbientAntiWick_apply_meanZero (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (f : PeriodicMeanZeroL2) :
    periodicAmbientAntiWick g S p hg hp a ha ha₁ f = (periodicMultiscaleAntiWick g S p hg hp a ha ha₁ f : PeriodicSignalL2) := by
  let Q := periodicMultiscaleAntiWick g S p hg hp a ha ha₁
  let J := periodicMeanZero.subtypeL
  let Jstar := @ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicSignalL2 _ _ _ _ _
    periodicMeanZeroComplete _ J
  have h := @LinearIsometry.adjoint_comp_self ℂ _ PeriodicMeanZeroL2 PeriodicSignalL2
    _ _ periodicMeanZeroComplete _ _ _ periodicMeanZero.subtypeₗᵢ
  have hJ : Jstar (J f) = f := DFunLike.congr_fun h f
  change J (Q (Jstar (J f))) = J (Q f)
  rw [hJ]

theorem periodicAmbientAntiWick_quadratic_nonneg (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (ha₀ : ∀ z, 0 ≤ a z) (f : PeriodicMeanZeroL2) :
    0 ≤ (⟪periodicAmbientAntiWick g S p hg hp a ha ha₁ f, (f : PeriodicSignalL2)⟫_ℂ).re := by
  rw [periodicAmbientAntiWick_apply_meanZero]
  exact @antiWick_quadratic_nonneg PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
    (periodicMultiscaleIsometry g S p hg hp) a ha ha₁ ha₀ f

/-- The ambient anti-Wick quadratic form is the weighted frame energy on
    mean-zero signals. -/
theorem periodicAmbientAntiWick_quadratic_lintegral (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (ha₀ : ∀ z, 0 ≤ a z) (f : PeriodicMeanZeroL2) :
    ENNReal.ofReal (⟪periodicAmbientAntiWick g S p hg hp a ha ha₁ f, (f : PeriodicSignalL2)⟫_ℂ).re =
      ∫⁻ z, ENNReal.ofReal (a z) * ‖periodicMultiscaleTransform g S p f z‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure := by
  let V := periodicMultiscaleIsometry g S p hg hp
  let Q := periodicMultiscaleAntiWick g S p hg hp a ha ha₁
  calc
    _ = ENNReal.ofReal (⟪Q f, f⟫_ℂ).re := by rw [periodicAmbientAntiWick_apply_meanZero]; rfl
    _ = ∫⁻ z, ENNReal.ofReal (a z) * ‖V f z‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure :=
      @antiWick_quadratic_lintegral PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V a ha ha₁ ha₀ f
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [coeFn_periodicMultiscaleIsometry g S p hg hp f] with z hz
      rw [show V f z = _ from hz]

/-- A finite union containing all active analysis bands contains the entire
    Fourier output of the ambient mask. -/
theorem periodicAmbientAntiWick_eq_finite_synthesis (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (K : Set ℤ) (hvanish : ∀ k ∉ K, ∀ z, a (k, z) = 0) (E : Finset WaveVector)
    (hE : ∀ k ∈ K, S k ⊆ E) (f : PeriodicSignalL2) :
    let Q := periodicAmbientAntiWick g S p hg hp a ha ha₁
    Q f = periodicModeSynthesis E (fun n => UnitAddTorus.mFourierCoeff (Q f) n) := by
  intro Q
  apply UnitAddTorus.mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr, mFourierCoeff_periodicModeSynthesis]
  split_ifs with hn
  · rfl
  · let Jstar := @ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicSignalL2 _ _ _ _ _
      periodicMeanZeroComplete _ periodicMeanZero.subtypeL
    exact mFourierCoeff_periodicMultiscaleAntiWick_eq_zero g S p hg hp a ha ha₁ K hvanish (Jstar f) n
      (fun k hk hnk => hn (hE k hk hnk))

theorem SolvesOn.hasDerivWithinAt_periodic_multiscale_energy {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity}
    {pressure : Pressure} (hu : SolvesOn (before T) ν u₀ u pressure) (hν : 0 < ν) (ht : t ∈ Ico 0 T)
    (E : Finset WaveVector) (i : Fin 3) (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    let Q := periodicAmbientAntiWick g S p hg hp a ha ha₁
    let c (s : ℝ) := velocityFourierCoeff (fun x => u (x, s))
    let F (s : ℝ) := periodicModeSynthesis E (fun n => c s n i)
    let D := periodicSpectralDerivative E
    let B := periodicModeSynthesis E (fun n => fullProjectedConvection (c t) (c t) n i)
    HasDerivWithinAt (fun s => (⟪Q (F s), F s⟫_ℂ).re / 2)
      (-ν * (∑ j, (⟪Q (D j (F t)), D j (F t)⟫_ℂ).re) -
        ν * (∑ j, (⟪D j (Q (F t)) - Q (D j (F t)), D j (F t)⟫_ℂ).re) -
        (⟪Q B, F t⟫_ℂ).re) (Ici t) t :=
  hu.hasDerivWithinAt_static_fourier_energy hν ht E _ (periodicAmbientAntiWick_adjoint_eq g S p hg hp a ha ha₁) i

/-- On a regular physical interval, integrate the finite-band identity with
    the exact diffusion commutator and full projected nonlinear work. -/
theorem SolvesOn.integral_static_fourier_energy_eq {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity}
    {pressure : Pressure} (hu : SolvesOn (before T) ν u₀ u pressure) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (E : Finset WaveVector)
    (Q : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (hQ : Q.adjoint = Q) (i : Fin 3) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let F (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
    let D := periodicSpectralDerivative E
    let B (t : ℝ) := periodicModeSynthesis E (fun n => fullProjectedConvection (c t) (c t) n i)
    (∫ t in r..s, -ν * (∑ j, (⟪Q (D j (F t)), D j (F t)⟫_ℂ).re) -
      ν * (∑ j, (⟪D j (Q (F t)) - Q (D j (F t)), D j (F t)⟫_ℂ).re) -
      (⟪Q (B t), F t⟫_ℂ).re) = (⟪Q (F s), F s⟫_ℂ).re / 2 - (⟪Q (F r), F r⟫_ℂ).re / 2 := by
  intro c F D B
  let I := Icc r s
  have hsub : I ⊆ Icc 0 s := Icc_subset_Icc_left hr
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs n
  have hF : ContinuousOn F I := by
    apply continuousOn_finset_sum
    intro n _
    exact ((continuous_apply i).comp_continuousOn ((hc n).mono hsub)).smul continuousOn_const
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hnonlin (n : WaveVector) : ContinuousOn (fun t => fullProjectedConvection (c t) (c t) n) I :=
    (smooth_lerayMode n).continuous.comp_continuousOn ((continuousOn_fullConvection hdec hdec hc hc n).mono hsub)
  have hB : ContinuousOn B I := by
    apply continuousOn_finset_sum
    intro n _
    exact ((continuous_apply i).comp_continuousOn (hnonlin n)).smul continuousOn_const
  have hpair {v w : ℝ → PeriodicSignalL2} (hv : ContinuousOn v I) (hw : ContinuousOn w I) :
      ContinuousOn (fun t => (⟪v t, w t⟫_ℂ).re) I :=
    Complex.continuous_re.comp_continuousOn (hv.inner hw)
  have hQF := Q.continuous.comp_continuousOn hF
  have hD (j : Fin 3) := (D j).continuous.comp_continuousOn hF
  have hQD (j : Fin 3) := Q.continuous.comp_continuousOn (hD j)
  have hDQ (j : Fin 3) := (D j).continuous.comp_continuousOn hQF
  have henergy := (hpair hQF hF).div_const (2 : ℝ)
  have hdiss := continuousOn_finset_sum Finset.univ fun j _ => hpair (hQD j) (hD j)
  have hcomm := continuousOn_finset_sum Finset.univ fun j _ => hpair ((hDQ j).sub (hQD j)) (hD j)
  have hwork := hpair (Q.continuous.comp_continuousOn hB) hF
  have hnegν : ContinuousOn (fun _ : ℝ => -ν) I := continuousOn_const
  have hipν : ContinuousOn (fun _ : ℝ => ν) I := continuousOn_const
  have hbalance := ((hnegν.mul hdiss).sub (hipν.mul hcomm)).sub hwork
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (by simpa only [uIcc_of_le hrs, I] using henergy) ?_
    (hbalance.intervalIntegrable_of_Icc hrs)
  intro t ht
  have ht' : t ∈ Ioo r s := by simpa only [min_eq_left hrs, max_eq_right hrs] using ht
  exact (hu.hasDerivWithinAt_static_fourier_energy hν ⟨hr.trans ht'.1.le, ht'.2.trans hs⟩ E Q hQ i).mono
    Ioi_subset_Ici_self

end NavierStokes
