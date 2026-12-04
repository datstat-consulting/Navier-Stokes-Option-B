import TransverseBandForcing

/-!
# The strain error at a cone center

Use a real orthonormal chart in which the central ray is the last coordinate.
Solenoidality bounds the normal amplitude by the cone aperture times the
transverse amplitude. This controls both the normal strain term and the
pressure correction in the centered transverse equation.
-/

open Filter MeasureTheory Set
open scoped Matrix

namespace NavierStokes

noncomputable def centralTransverseStrain (A : Matrix (Fin 3) (Fin 3) ℝ) : TransverseCovariance :=
  (A.submatrix Fin.castSucc Fin.castSucc).map Complex.ofReal

noncomputable def affineRayStrain (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (a : Fin 3 → ℂ) : ℂ :=
  ∑ j, (n j : ℂ) * ((A.map Complex.ofReal) *ᵥ a) j

/-- The correction to the transverse strain in the moving central frame.
    Its first term includes the normal velocity of the transverse basis. -/
noncomputable def affineConeCorrection (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (a : Fin 3 → ℂ) (i : Fin 2) : ℂ :=
  ((A (Fin.last 2) i.castSucc - A i.castSucc (Fin.last 2) : ℝ) : ℂ) * a (Fin.last 2) +
    2 * (n i.castSucc : ℂ) * affineRayStrain A n a

private theorem norm_transverse_component_le (a : Fin 2 → ℂ) (i : Fin 2) :
    ‖a i‖ ≤ Real.sqrt (∑ j, ‖a j‖ ^ 2) := by
  calc
    ‖a i‖ = Real.sqrt (‖a i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ i))

/-- The centered transverse strain has the opposite trace to the normal
    entry, so the central ray's frequency rate cancels its trace. -/
theorem centralTransverseStrain_trace_re {A : Matrix (Fin 3) (Fin 3) ℝ} (htrace : A.trace = 0) :
    (centralTransverseStrain A).trace.re = -A (Fin.last 2) (Fin.last 2) := by
  change (∑ j, A j j) = 0 at htrace
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two] at htrace
  simp only [centralTransverseStrain, Matrix.trace_fin_two, Matrix.map_apply, Matrix.submatrix_apply,
    Complex.add_re, Complex.ofReal_re]
  linarith only [htrace]

/-- The affine ray equation (F.2) gives the frequency rate (F.3) when the
    central ray is placed on the last coordinate axis. -/
theorem hasDerivWithinAt_centeredRayFrequency {A : Matrix (Fin 3) (Fin 3) ℝ}
    {ray : ℝ → Fin 3 → ℝ} {freq₀ t : ℝ} {J : Set ℝ} (hfreq₀ : 0 < freq₀)
    (hcenter : ray t = fun j => if j = Fin.last 2 then freq₀ else 0)
    (hray : ∀ j, HasDerivWithinAt (fun s => ray s j) (-((Aᵀ) *ᵥ ray t) j) J t) :
    HasDerivWithinAt (fun s => Real.sqrt (∑ j, ray s j ^ 2))
      (-A (Fin.last 2) (Fin.last 2) * freq₀) J t := by
  have hA (j : Fin 3) : (Aᵀ *ᵥ ray t) j = A (Fin.last 2) j * freq₀ := by
    simp [Matrix.mulVec, dotProduct, hcenter, mul_ite]
  have hterm (j : Fin 3) : HasDerivWithinAt (fun s => ray s j ^ 2)
      (if j = Fin.last 2 then -2 * A (Fin.last 2) (Fin.last 2) * freq₀ ^ 2 else 0) J t := by
    have h := (hray j).mul (hray j)
    convert h using 1
    · funext s
      exact pow_two _
    · rw [hA, hcenter]
      by_cases hj : j = Fin.last 2
      · subst j
        simp only [if_true]
        ring
      · simp only [if_neg hj, mul_zero, zero_mul, add_zero]
  have hsum : HasDerivWithinAt (fun s => ∑ j, ray s j ^ 2)
      (-2 * A (Fin.last 2) (Fin.last 2) * freq₀ ^ 2) J t := by
    simpa using (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => hterm j)
  have hsq : (∑ j, ray t j ^ 2) = freq₀ ^ 2 := by
    simp [hcenter, apply_ite (fun x : ℝ => x ^ 2)]
  have hp : 0 < ∑ j, ray t j ^ 2 := by rw [hsq]; positivity
  have h := (Real.hasDerivAt_sqrt hp.ne').comp_hasDerivWithinAt t hsum
  convert h using 1
  rw [hsq, Real.sqrt_sq hfreq₀.le]
  field_simp [hfreq₀.ne']

/-- The transverse part of (F.4), with the derivative of the moving basis
    included, splits into central strain and the cone correction. -/
theorem centered_affineModeRate_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) (a : Fin 3 → ℂ)
    (i : Fin 2) :
    -((A.map Complex.ofReal) *ᵥ a) i.castSucc + 2 * (n i.castSucc : ℂ) * affineRayStrain A n a +
        (A (Fin.last 2) i.castSucc : ℂ) * a (Fin.last 2) =
      -((centralTransverseStrain A) *ᵥ fun j : Fin 2 => a j.castSucc) i + affineConeCorrection A n a i := by
  simp only [affineConeCorrection, centralTransverseStrain, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Matrix.submatrix_apply, Complex.ofReal_sub]
  rw [Fin.sum_univ_castSucc (fun j : Fin 3 => (A i.castSucc j : ℂ) * a j)]
  ring

/-- The angular covariance error is of first order in the cone aperture.
    `M` bounds the entries of the real strain in the central chart. -/
theorem norm_affineConeCorrection_le {A : Matrix (Fin 3) (Fin 3) ℝ}
    {n : Fin 3 → ℝ} {a : Fin 3 → ℂ} {aperture M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) (hap : 0 ≤ aperture) (hhalf : aperture ≤ 1 / 2)
    (hunit : (∑ j, n j ^ 2) = 1) (hcone : ∀ j, |n j - (if j = Fin.last 2 then 1 else 0)| ≤ aperture)
    (hdiv : (∑ j, (n j : ℂ) * a j) = 0) (i : Fin 2) :
    ‖affineConeCorrection A n a i‖ ≤ 44 * aperture * M * Real.sqrt (∑ j : Fin 2, ‖a j.castSucc‖ ^ 2) := by
  let H := Real.sqrt (∑ j : Fin 2, ‖a j.castSucc‖ ^ 2)
  let l := Fin.last 2
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have ha (j : Fin 2) : ‖a j.castSucc‖ ≤ H := norm_transverse_component_le (fun k => a k.castSucc) j
  have hn (j : Fin 3) : ‖(n j : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
    rw [sq_abs, one_pow, ← hunit]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (n k)) (Finset.mem_univ j)
  have hnt (j : Fin 2) : ‖(n j.castSucc : ℂ)‖ ≤ aperture := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa only [Fin.castSucc_ne_last, if_false, sub_zero] using hcone j.castSucc
  have hnL : (1 / 2 : ℝ) ≤ n l := by
    have hl : |n l - 1| ≤ aperture := by simpa [l] using hcone l
    linarith only [(abs_le.mp hl).1, hhalf]
  have hlong : ‖a l‖ ≤ 4 * aperture * H := by
    have heq : (n l : ℂ) * a l = -(∑ j : Fin 2, (n j.castSucc : ℂ) * a j.castSucc) := by
      have hs := Fin.sum_univ_castSucc (fun j : Fin 3 => (n j : ℂ) * a j)
      rw [hdiv] at hs
      change (0 : ℂ) = (∑ j : Fin 2, (n j.castSucc : ℂ) * a j.castSucc) + (n l : ℂ) * a l at hs
      linear_combination -hs
    have hh : (1 / 2 : ℝ) * ‖a l‖ ≤ 2 * aperture * H := calc
      _ ≤ ‖(n l : ℂ)‖ * ‖a l‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ n l)]
        exact mul_le_mul_of_nonneg_right hnL (norm_nonneg _)
      _ = ‖∑ j : Fin 2, (n j.castSucc : ℂ) * a j.castSucc‖ := by rw [← norm_mul, heq, norm_neg]
      _ ≤ ∑ j : Fin 2, ‖(n j.castSucc : ℂ) * a j.castSucc‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 2, aperture * H := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (hnt j) (ha j) (norm_nonneg _) hap
      _ = _ := by simp only [Fin.sum_univ_two]; ring
    linarith only [hh]
  have hall (j : Fin 3) : ‖a j‖ ≤ 2 * H := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact hlong.trans (by nlinarith only [mul_le_mul_of_nonneg_right hhalf hH])
    · exact (ha k).trans (by linarith only [hH])
  have hAamp (j : Fin 3) : ‖((A.map Complex.ofReal) *ᵥ a) j‖ ≤ 6 * M * H := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    calc
      ‖∑ k : Fin 3, (A j k : ℂ) * a k‖ ≤ ∑ k : Fin 3, ‖(A j k : ℂ) * a k‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, M * (2 * H) := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hA j k) (hall k) (norm_nonneg _) hM
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  have hray : ‖affineRayStrain A n a‖ ≤ 18 * M * H := by
    unfold affineRayStrain
    calc
      _ ≤ ∑ j : Fin 3, ‖(n j : ℂ) * ((A.map Complex.ofReal) *ᵥ a) j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, 6 * M * H := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hn j) (hAamp j) (norm_nonneg _) zero_le_one
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  have hdif : ‖((A l i.castSucc - A i.castSucc l : ℝ) : ℂ)‖ ≤ 2 * M := by
    rw [Complex.ofReal_sub]
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith only [hA l i.castSucc, hA i.castSucc l]
  calc
    ‖affineConeCorrection A n a i‖ ≤ ‖((A l i.castSucc - A i.castSucc l : ℝ) : ℂ) * a l‖ +
        ‖2 * (n i.castSucc : ℂ) * affineRayStrain A n a‖ := norm_add_le _ _
    _ ≤ (2 * M) * (4 * aperture * H) + (2 * aperture) * (18 * M * H) := by
      rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact add_le_add (mul_le_mul hdif hlong (norm_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hnt i) zero_le_two) hray (norm_nonneg _) (by positivity))
    _ = _ := by ring

noncomputable def centeredTransverseAmplitude (frame : Matrix (Fin 3) (Fin 3) ℝ)
    (a : Fin 3 → ℂ) (i : Fin 2) : ℂ :=
  ∑ j, (frame j i.castSucc : ℂ) * a j

@[simp] theorem centeredTransverseAmplitude_one (a : Fin 3 → ℂ) (i : Fin 2) :
    centeredTransverseAmplitude 1 a i = a i.castSucc := by
  simp [centeredTransverseAmplitude, Matrix.one_apply, apply_ite (Complex.ofReal : ℝ → ℂ), ite_mul]

/-- In an orthonormal chart centered at the time of evaluation, the
    derivative of the transverse basis supplies the normal term in the cone
    correction. The basis rate uses the parallel frame along the central ray. -/
theorem hasDerivWithinAt_centeredTransverseAmplitude {frame : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {amp : ℝ → Fin 3 → ℂ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {n : Fin 3 → ℝ} {forcing : Fin 3 → ℂ} {ν speed t : ℝ} {J : Set ℝ}
    (hframe₀ : frame t = 1)
    (hframe : ∀ j (i : Fin 2), HasDerivWithinAt (fun s => frame s j i.castSucc)
      (if j = Fin.last 2 then A (Fin.last 2) i.castSucc else 0) J t)
    (hamp : ∀ j, HasDerivWithinAt (fun s => amp s j)
      (-((A.map Complex.ofReal) *ᵥ amp t) j + 2 * (n j : ℂ) * affineRayStrain A n (amp t) -
        ((ν * speed ^ 2 : ℝ) : ℂ) * amp t j + forcing j) J t) (i : Fin 2) :
    HasDerivWithinAt (fun s => centeredTransverseAmplitude (frame s) (amp s) i)
      ((-(centralTransverseStrain A *ᵥ centeredTransverseAmplitude (frame t) (amp t)) -
        ((ν * speed ^ 2 : ℝ) : ℂ) • centeredTransverseAmplitude (frame t) (amp t) +
        (fun j : Fin 2 => forcing j.castSucc + affineConeCorrection A n (amp t) j)) i) J t := by
  let d (j : Fin 3) := -((A.map Complex.ofReal) *ᵥ amp t) j + 2 * (n j : ℂ) * affineRayStrain A n (amp t) -
    ((ν * speed ^ 2 : ℝ) : ℂ) * amp t j + forcing j
  have hterm (j : Fin 3) : HasDerivWithinAt (fun s => (frame s j i.castSucc : ℂ) * amp s j)
      (((if j = Fin.last 2 then A (Fin.last 2) i.castSucc else 0 : ℝ) : ℂ) * amp t j +
        (frame t j i.castSucc : ℂ) * d j) J t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hframe j i)).mul (hamp j)
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => hterm j
  have hcenter : centeredTransverseAmplitude (frame t) (amp t) = fun j => amp t j.castSucc := by
    funext j
    rw [hframe₀, centeredTransverseAmplitude_one]
  convert h using 1
  rw [hcenter, Finset.sum_add_distrib]
  simp only [hframe₀, Matrix.one_apply, apply_ite (Complex.ofReal : ℝ → ℂ),
    Complex.ofReal_zero, Complex.ofReal_one, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [d]
  linear_combination -(centered_affineModeRate_eq A n (amp t) i)

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Summing the modewise cone correction gives the covariance estimate
    needed in the angular absorption term of the Galerkin payment. -/
theorem norm_transverseBandCovarianceSource_affineCone_le {A : Matrix (Fin 3) (Fin 3) ℝ}
    {weight : X → ℝ} {n : X → Fin 3 → ℝ} {a : X → Fin 3 → ℂ} {aperture M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) (hap : 0 ≤ aperture) (hhalf : aperture ≤ 1 / 2)
    (hweight : ∀ x, 0 ≤ weight x) (hunit : ∀ x, weight x ≠ 0 → (∑ j, n x j ^ 2) = 1)
    (hcone : ∀ x, weight x ≠ 0 → ∀ j, |n x j - (if j = Fin.last 2 then 1 else 0)| ≤ aperture)
    (hdiv : ∀ x, weight x ≠ 0 → (∑ j, (n x j : ℂ) * a x j) = 0) (i j : Fin 2) :
    let u (x : X) (k : Fin 2) := a x k.castSucc
    ‖transverseBandCovarianceSource Measure.count weight u (fun x => affineConeCorrection A (n x) (a x)) i j‖ ≤
      (88 * aperture * M) * transverseEnergy (transverseBandCovariance Measure.count weight u) := by
  intro u
  let q (x : X) := affineConeCorrection A (n x) (a x)
  let H (x : X) := Real.sqrt (∑ k, ‖u x k‖ ^ 2)
  have hE := transverseEnergy_transverseBandCovariance (μ := Measure.count) (weight := weight) (amp := u)
    (fun _ => Integrable.of_finite)
  change ‖∫ x, (weight x : ℂ) * (q x i * star (u x j) + u x i * star (q x j)) ∂Measure.count‖ ≤ _
  rw [hE, integral_count, integral_count, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  by_cases hz : weight x = 0
  · simp [hz]
  have hq (k : Fin 2) : ‖q x k‖ ≤ 44 * aperture * M * H x :=
    norm_affineConeCorrection_le hM hA hap hhalf (hunit x hz) (hcone x hz) (hdiv x hz) k
  have hu (k : Fin 2) : ‖u x k‖ ≤ H x := norm_transverse_component_le (u x) k
  have hH : 0 ≤ H x := Real.sqrt_nonneg _
  have hH₂ : H x ^ 2 = ∑ k, ‖u x k‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hweight x), ← hH₂]
  calc
    _ ≤ weight x * (‖q x i‖ * ‖u x j‖ + ‖u x i‖ * ‖q x j‖) := by
      apply mul_le_mul_of_nonneg_left _ (hweight x)
      simpa only [norm_mul, norm_star] using norm_add_le (q x i * star (u x j)) (u x i * star (q x j))
    _ ≤ weight x * ((44 * aperture * M * H x) * H x + H x * (44 * aperture * M * H x)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul (hq i) (hu j) (norm_nonneg _) (by positivity))
          (mul_le_mul (hu i) (hq j) (norm_nonneg _) hH)) (hweight x)
    _ = _ := by ring

/-- The centered Galerkin packet estimate with the angular covariance bound
    supplied by the solenoidal mode equations. -/
theorem hasDerivWithinAt_centeredGalerkinInvariant_payment
    {frame : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {amp : ℝ → X → Fin 3 → ℂ} {forcing : X → Fin 3 → ℂ} {n : X → Fin 3 → ℝ}
    {weight speed : X → ℝ} {freq : ℝ → ℝ} {t ν edge upper aperture M δ : ℝ} {J : Set ℝ}
    (hframe₀ : frame t = 1) (htrace : A.trace = 0)
    (hframe : ∀ j (i : Fin 2), HasDerivWithinAt (fun s => frame s j i.castSucc)
      (if j = Fin.last 2 then A (Fin.last 2) i.castSucc else 0) J t)
    (hamp : ∀ x j, HasDerivWithinAt (fun s => amp s x j)
      (-((A.map Complex.ofReal) *ᵥ amp t x) j + 2 * (n x j : ℂ) * affineRayStrain A (n x) (amp t x) -
        ((ν * speed x ^ 2 : ℝ) : ℂ) * amp t x j + forcing x j) J t)
    (hfreq : HasDerivWithinAt freq (-A (Fin.last 2) (Fin.last 2) * freq t) J t)
    (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) (hap : 0 ≤ aperture) (hhalf : aperture ≤ 1 / 2)
    (hweight : ∀ x, 0 ≤ weight x) (hunit : ∀ x, weight x ≠ 0 → (∑ j, n x j ^ 2) = 1)
    (hcone : ∀ x, weight x ≠ 0 → ∀ j, |n x j - (if j = Fin.last 2 then 1 else 0)| ≤ aperture)
    (hdiv : ∀ x, weight x ≠ 0 → (∑ j, (n x j : ℂ) * amp t x j) = 0)
    (hband : ∀ x, weight x ≠ 0 → (edge * freq t) ^ 2 ≤ speed x ^ 2)
    (hupper : ∀ x, weight x ≠ 0 → Real.sqrt (1 + speed x ^ 2) ≤ upper * freq t)
    (hpos : 0 ≤ freq t) (hν : 0 < ν) (hedge : 0 < edge) (hδ : 0 < δ) (hu : 0 ≤ upper)
    (hcal : 2 * (88 * aperture * M) / δ ≤ (ν * edge ^ 2 / 2) * freq t ^ 2) :
    let C (s : ℝ) := transverseBandCovariance Measure.count weight (fun x => centeredTransverseAmplitude (frame s) (amp s x))
    let ρ := transverseBandForcingNorm Measure.count weight speed (fun x i => forcing x i.castSucc)
    0 < transverseEnergy (C t) → δ ≤ transverseDet (normalizedTransverseCovariance (C t)) →
    ∃ I', HasDerivWithinAt (fun s => affinePacketInvariant (freq s) (C s)) I' J t ∧
      I' + (ν * edge ^ 2) * freq t ^ 2 * affinePacketInvariant (freq t) (C t) ≤
        (4 * Real.sqrt upper / (Real.sqrt δ * Real.sqrt (Real.sqrt δ))) ^ 2 / (2 * (ν * edge ^ 2)) * ρ ^ 2 := by
  intro C ρ hE hpol
  let u (s : ℝ) (x : X) := centeredTransverseAmplitude (frame s) (amp s x)
  let q (x : X) := affineConeCorrection A (n x) (amp t x)
  have hu₀ : u t = fun x (i : Fin 2) => amp t x i.castSucc := by
    funext x i
    dsimp only [u]
    rw [hframe₀, centeredTransverseAmplitude_one]
  have hQ (i j : Fin 2) : ‖transverseBandCovarianceSource Measure.count weight (u t) q i j‖ ≤
      (88 * aperture * M) * transverseEnergy (C t) := by
    change ‖transverseBandCovarianceSource Measure.count weight (u t) q i j‖ ≤
      (88 * aperture * M) * transverseEnergy (transverseBandCovariance Measure.count weight (u t))
    rw [hu₀]
    exact norm_transverseBandCovarianceSource_affineCone_le hM hA hap hhalf hweight hunit hcone hdiv i j
  have hrate : HasDerivWithinAt freq (freq t * (centralTransverseStrain A).trace.re + 0) J t := by
    simpa only [centralTransverseStrain_trace_re htrace, add_zero, mul_comm] using hfreq
  exact hasDerivWithinAt_transverseGalerkinInvariant_payment_of_forcingNorm (α := 0) (ε := 88 * aperture * M)
    hweight hband hupper
    (fun x i => hasDerivWithinAt_centeredTransverseAmplitude hframe₀ hframe (hamp x) i) hrate
    hpos hν hedge hδ hu (by simp) (by positivity) (by simpa using hcal) hE hpol hQ

end NavierStokes
