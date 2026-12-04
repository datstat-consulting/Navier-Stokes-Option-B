import AffinePacketCone

/-!
# Packet payment in an orthogonal moving frame

At a given time, a constant orthogonal change of physical coordinates puts
the moving frame at the identity. It preserves the projected transverse
amplitudes and both equations used in the centered packet estimate.
-/

open MeasureTheory Set
open scoped Matrix Topology

namespace NavierStokes

private theorem ofRealMatrix_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem ofRealMatrix_transpose (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := rfl

private theorem ofRealMatrix_orthogonal {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) :
    (O.map Complex.ofReal)ᵀ * O.map Complex.ofReal = 1 := by
  rw [← ofRealMatrix_transpose, ← ofRealMatrix_mul, hO]
  exact Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one

private theorem ofRealVector_mulVec (O : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    (fun j => ((O *ᵥ n) j : ℂ)) = O.map Complex.ofReal *ᵥ (fun j => (n j : ℂ)) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem dotProduct_orthogonalMulVec {R : Type*} [CommSemiring R]
    {O : Matrix (Fin 3) (Fin 3) R} (hO : Oᵀ * O = 1) (a b : Fin 3 → R) :
    (O *ᵥ a) ⬝ᵥ (O *ᵥ b) = a ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

theorem centeredTransverseAmplitude_orthogonal {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : Oᵀ * O = 1) (F : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℂ) :
    centeredTransverseAmplitude (O * F) (O.map Complex.ofReal *ᵥ a) = centeredTransverseAmplitude F a := by
  funext i
  change (((O * F)ᵀ.map Complex.ofReal) *ᵥ (O.map Complex.ofReal *ᵥ a)) i.castSucc =
    ((Fᵀ.map Complex.ofReal) *ᵥ a) i.castSucc
  simp only [Matrix.transpose_mul, ofRealMatrix_mul, ofRealMatrix_transpose, Matrix.mulVec_mulVec, mul_assoc,
    ofRealMatrix_orthogonal hO, mul_one]

private theorem ofRealMatrix_conjugate_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ)
    {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (a : Fin 3 → ℂ) :
    (O * A * Oᵀ).map Complex.ofReal *ᵥ (O.map Complex.ofReal *ᵥ a) =
      O.map Complex.ofReal *ᵥ (A.map Complex.ofReal *ᵥ a) := by
  simp only [ofRealMatrix_mul, ofRealMatrix_transpose, Matrix.mulVec_mulVec, mul_assoc,
    ofRealMatrix_orthogonal hO, mul_one]

theorem affineRayStrain_orthogonal (A : Matrix (Fin 3) (Fin 3) ℝ)
    {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (n : Fin 3 → ℝ) (a : Fin 3 → ℂ) :
    affineRayStrain (O * A * Oᵀ) (O *ᵥ n) (O.map Complex.ofReal *ᵥ a) = affineRayStrain A n a := by
  change (fun j => ((O *ᵥ n) j : ℂ)) ⬝ᵥ ((O * A * Oᵀ).map Complex.ofReal *ᵥ (O.map Complex.ofReal *ᵥ a)) =
    (fun j => (n j : ℂ)) ⬝ᵥ (A.map Complex.ofReal *ᵥ a)
  rw [ofRealVector_mulVec, ofRealMatrix_conjugate_mulVec A hO, dotProduct_orthogonalMulVec (ofRealMatrix_orthogonal hO)]

/-- The affine Fourier amplitude rate in (F.4), with an external forcing. -/
noncomputable def affineModeRate (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) (a : Fin 3 → ℂ)
    (ν speed : ℝ) (forcing : Fin 3 → ℂ) : Fin 3 → ℂ :=
  -(A.map Complex.ofReal *ᵥ a) + (2 * affineRayStrain A n a) • (fun j => (n j : ℂ)) -
    ((ν * speed ^ 2 : ℝ) : ℂ) • a + forcing

theorem affineModeRate_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) (a : Fin 3 → ℂ)
    (ν speed : ℝ) (forcing : Fin 3 → ℂ) (j : Fin 3) :
    affineModeRate A n a ν speed forcing j = -((A.map Complex.ofReal) *ᵥ a) j +
      2 * (n j : ℂ) * affineRayStrain A n a - ((ν * speed ^ 2 : ℝ) : ℂ) * a j + forcing j := by
  simp only [affineModeRate, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem affineModeRate_orthogonal (A : Matrix (Fin 3) (Fin 3) ℝ)
    {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (n : Fin 3 → ℝ) (a : Fin 3 → ℂ)
    (ν speed : ℝ) (forcing : Fin 3 → ℂ) :
    O.map Complex.ofReal *ᵥ affineModeRate A n a ν speed forcing =
      affineModeRate (O * A * Oᵀ) (O *ᵥ n) (O.map Complex.ofReal *ᵥ a) ν speed (O.map Complex.ofReal *ᵥ forcing) := by
  simp only [affineModeRate, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul,
    ofRealVector_mulVec, ofRealMatrix_conjugate_mulVec A hO, affineRayStrain_orthogonal A hO]

/-- Frequency of the central ray in physical coordinates. -/
noncomputable def affineRayFrequency (r : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ j, r j ^ 2)

private theorem affineRayFrequency_orthogonal {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : Oᵀ * O = 1) (r : Fin 3 → ℝ) : affineRayFrequency (O *ᵥ r) = affineRayFrequency r := by
  have h := dotProduct_orthogonalMulVec hO r r
  simpa only [affineRayFrequency, dotProduct, pow_two] using congrArg Real.sqrt h

private theorem hasDerivWithinAt_movingCentralRayFrequency {A O : Matrix (Fin 3) (Fin 3) ℝ}
    {ray : ℝ → Fin 3 → ℝ} {t : ℝ} {J : Set ℝ} (hO : Oᵀ * O = 1)
    (hpos : 0 < affineRayFrequency (ray t))
    (hcenter : O *ᵥ ray t = fun j => if j = Fin.last 2 then affineRayFrequency (ray t) else 0)
    (hray : ∀ j, HasDerivWithinAt (fun s => ray s j) (-(Aᵀ *ᵥ ray t) j) J t) :
    HasDerivWithinAt (fun s => affineRayFrequency (ray s))
      (-(O * A * Oᵀ) (Fin.last 2) (Fin.last 2) * affineRayFrequency (ray t)) J t := by
  have hrot (j : Fin 3) : HasDerivWithinAt (fun s => (O *ᵥ ray s) j)
      (-((O * A * Oᵀ)ᵀ *ᵥ (O *ᵥ ray t)) j) J t := by
    have h : HasDerivWithinAt (fun s => (O *ᵥ ray s) j) ((O *ᵥ -(Aᵀ *ᵥ ray t)) j) J t :=
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ => (hray k).const_mul (O j k)
    simpa only [Matrix.mulVec_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, mul_assoc, hO, mul_one, Pi.neg_apply] using h
  have h := hasDerivWithinAt_centeredRayFrequency hpos hcenter hrot
  change HasDerivWithinAt (fun s => affineRayFrequency (O *ᵥ ray s)) _ J t at h
  simpa only [affineRayFrequency_orthogonal hO] using h

private theorem star_ofRealMatrix_mulVec (O : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℂ) :
    star (O.map Complex.ofReal *ᵥ a) = O.map Complex.ofReal *ᵥ star a := by
  funext j
  have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, star_sum, star_mul', hreal]

private theorem re_dotProduct_star_self (a : Fin 3 → ℂ) : (star a ⬝ᵥ a).re = ∑ j, ‖a j‖ ^ 2 := by
  have hm (j : Fin 3) : star (a j) * a j = (‖a j‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  simp only [dotProduct, Pi.star_apply, hm, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Projection onto the two moving transverse axes contracts the physical
    squared amplitude. -/
theorem centeredTransverseAmplitude_energy_le {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : Fᵀ * F = 1) (a : Fin 3 → ℂ) : (∑ i, ‖centeredTransverseAmplitude F a i‖ ^ 2) ≤ ∑ j, ‖a j‖ ^ 2 := by
  let O := Fᵀ
  let w := O.map Complex.ofReal *ᵥ a
  have hO : Oᵀ * O = 1 := mul_eq_one_comm.mp hF
  have h := dotProduct_orthogonalMulVec (ofRealMatrix_orthogonal hO) (star a) a
  rw [← star_ofRealMatrix_mulVec O a] at h
  have he : (∑ j, ‖w j‖ ^ 2) = ∑ j, ‖a j‖ ^ 2 := by
    simpa only [re_dotProduct_star_self] using congrArg Complex.re h
  change (∑ i : Fin 2, ‖w i.castSucc‖ ^ 2) ≤ ∑ j, ‖a j‖ ^ 2
  rw [← he, Fin.sum_univ_castSucc (fun j : Fin 3 => ‖w j‖ ^ 2)]
  exact le_add_of_nonneg_right (sq_nonneg ‖w (Fin.last 2)‖)

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The Galerkin packet estimate along a moving parallel frame, with the
    instantaneous centering performed by an orthogonal change of coordinates. -/
theorem hasDerivWithinAt_movingGalerkinInvariant_payment
    {frame : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {amp : ℝ → X → Fin 3 → ℂ} {forcing : X → Fin 3 → ℂ} {n : X → Fin 3 → ℝ}
    {ray : ℝ → Fin 3 → ℝ} {weight speed : X → ℝ} {t ν edge upper aperture M δ : ℝ} {J : Set ℝ}
    (hframe₀ : (frame t)ᵀ * frame t = 1) (htrace : A.trace = 0)
    (hframe : ∀ j (i : Fin 2), HasDerivWithinAt (fun s => frame s j i.castSucc)
      (frame t j (Fin.last 2) * ((frame t)ᵀ * A * frame t) (Fin.last 2) i.castSucc) J t)
    (hamp : ∀ x j, HasDerivWithinAt (fun s => amp s x j) (affineModeRate A (n x) (amp t x) ν (speed x) (forcing x) j) J t)
    (hray : ∀ j, HasDerivWithinAt (fun s => ray s j) (-(Aᵀ *ᵥ ray t) j) J t)
    (hray₀ : ray t = affineRayFrequency (ray t) • (fun j => frame t j (Fin.last 2)))
    (hpos : 0 < affineRayFrequency (ray t)) (hM : 0 ≤ M)
    (hA : ∀ i j, |((frame t)ᵀ * A * frame t) i j| ≤ M) (hap : 0 ≤ aperture) (hhalf : aperture ≤ 1 / 2)
    (hweight : ∀ x, 0 ≤ weight x) (hunit : ∀ x, weight x ≠ 0 → (∑ j, n x j ^ 2) = 1)
    (hcone : ∀ x, weight x ≠ 0 → ∀ j,
      |((frame t)ᵀ *ᵥ n x) j - (if j = Fin.last 2 then 1 else 0)| ≤ aperture)
    (hdiv : ∀ x, weight x ≠ 0 → (∑ j, (n x j : ℂ) * amp t x j) = 0)
    (hband : ∀ x, weight x ≠ 0 → (edge * affineRayFrequency (ray t)) ^ 2 ≤ speed x ^ 2)
    (hupper : ∀ x, weight x ≠ 0 → Real.sqrt (1 + speed x ^ 2) ≤ upper * affineRayFrequency (ray t))
    (hν : 0 < ν) (hedge : 0 < edge) (hδ : 0 < δ) (hu : 0 ≤ upper)
    (hcal : 2 * (88 * aperture * M) / δ ≤ (ν * edge ^ 2 / 2) * affineRayFrequency (ray t) ^ 2) :
    let C (s : ℝ) := transverseBandCovariance Measure.count weight (fun x => centeredTransverseAmplitude (frame s) (amp s x))
    let ρ := transverseBandForcingNorm Measure.count weight speed (fun x => centeredTransverseAmplitude (frame t) (forcing x))
    0 < transverseEnergy (C t) → δ ≤ transverseDet (normalizedTransverseCovariance (C t)) →
    ∃ I', HasDerivWithinAt (fun s => affinePacketInvariant (affineRayFrequency (ray s)) (C s)) I' J t ∧
      I' + (ν * edge ^ 2) * affineRayFrequency (ray t) ^ 2 * affinePacketInvariant (affineRayFrequency (ray t)) (C t) ≤
        (4 * Real.sqrt upper / (Real.sqrt δ * Real.sqrt (Real.sqrt δ))) ^ 2 / (2 * (ν * edge ^ 2)) * ρ ^ 2 := by
  intro C ρ hE hpol
  let O := (frame t)ᵀ
  let A₀ := O * A * Oᵀ
  let frame₀ (s : ℝ) := O * frame s
  let amp₀ (s : ℝ) (x : X) := O.map Complex.ofReal *ᵥ amp s x
  let forcing₀ (x : X) := O.map Complex.ofReal *ᵥ forcing x
  let n₀ (x : X) := O *ᵥ n x
  have hId : frame₀ t = 1 := hframe₀
  have hO : Oᵀ * O = 1 := mul_eq_one_comm.mp hframe₀
  have hAt : A₀.trace = 0 := by
    change (O * A * Oᵀ).trace = 0
    rw [Matrix.trace_mul_comm _ Oᵀ, ← mul_assoc, hO, one_mul, htrace]
  have hcol (j : Fin 3) : (∑ k, O j k * frame t k (Fin.last 2)) = (1 : Matrix (Fin 3) (Fin 3) ℝ) j (Fin.last 2) := by
    exact congrArg (fun F : Matrix (Fin 3) (Fin 3) ℝ => F j (Fin.last 2)) hId
  have hframe' (j : Fin 3) (i : Fin 2) : HasDerivWithinAt (fun s => frame₀ s j i.castSucc)
      (if j = Fin.last 2 then A₀ (Fin.last 2) i.castSucc else 0) J t := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ => (hframe k i).const_mul (O j k)
    convert h using 1
    change _ = ∑ k, O j k * (frame t k (Fin.last 2) * A₀ (Fin.last 2) i.castSucc)
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hcol, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have hamp' (x : X) (j : Fin 3) : HasDerivWithinAt (fun s => amp₀ s x j)
      (-((A₀.map Complex.ofReal) *ᵥ amp₀ t x) j + 2 * (n₀ x j : ℂ) * affineRayStrain A₀ (n₀ x) (amp₀ t x) -
        ((ν * speed x ^ 2 : ℝ) : ℂ) * amp₀ t x j + forcing₀ x j) J t := by
    have h : HasDerivWithinAt (fun s => amp₀ s x j)
        ((O.map Complex.ofReal *ᵥ affineModeRate A (n x) (amp t x) ν (speed x) (forcing x)) j) J t :=
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ => (hamp x k).const_mul (O j k : ℂ)
    simpa only [affineModeRate_orthogonal A hO, affineModeRate_apply] using h
  have hr : O *ᵥ ray t = fun j => if j = Fin.last 2 then affineRayFrequency (ray t) else 0 := by
    have hc : O *ᵥ (fun k => frame t k (Fin.last 2)) = fun j => if j = Fin.last 2 then 1 else 0 := by
      funext j
      change (∑ k, O j k * frame t k (Fin.last 2)) = _
      rw [hcol, Matrix.one_apply]
    calc
      O *ᵥ ray t = O *ᵥ (affineRayFrequency (ray t) • fun k => frame t k (Fin.last 2)) :=
        congrArg (fun v => O *ᵥ v) hray₀
      _ = _ := by
        rw [Matrix.mulVec_smul, hc]
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hfreq := hasDerivWithinAt_movingCentralRayFrequency hO hpos hr hray
  have hunit' (x : X) (hx : weight x ≠ 0) : (∑ j, n₀ x j ^ 2) = 1 := by
    have h := dotProduct_orthogonalMulVec hO (n x) (n x)
    simp only [dotProduct, ← pow_two] at h
    exact h.trans (hunit x hx)
  have hdiv' (x : X) (hx : weight x ≠ 0) : (∑ j, (n₀ x j : ℂ) * amp₀ t x j) = 0 := by
    change (fun j => ((O *ᵥ n x) j : ℂ)) ⬝ᵥ (O.map Complex.ofReal *ᵥ amp t x) = 0
    rw [ofRealVector_mulVec, dotProduct_orthogonalMulVec (ofRealMatrix_orthogonal hO)]
    exact hdiv x hx
  have hC (s : ℝ) : transverseBandCovariance Measure.count weight
      (fun x => centeredTransverseAmplitude (frame₀ s) (amp₀ s x)) = C s := by
    change transverseBandCovariance Measure.count weight (fun x => centeredTransverseAmplitude (O * frame s)
      (O.map Complex.ofReal *ᵥ amp s x)) = _
    simp only [centeredTransverseAmplitude_orthogonal hO, C]
  have hρ : transverseBandForcingNorm Measure.count weight speed (fun x (i : Fin 2) => forcing₀ x i.castSucc) = ρ := by
    have hf (x : X) : centeredTransverseAmplitude (frame t) (forcing x) = fun i => forcing₀ x i.castSucc := by
      funext i
      rfl
    simp only [ρ, hf]
  have h := hasDerivWithinAt_centeredGalerkinInvariant_payment hId hAt hframe' hamp' hfreq
    hM hA hap hhalf hweight hunit' hcone hdiv' hband hupper hpos.le hν hedge hδ hu hcal
  simpa only [hC, hρ] using h (by simpa only [hC] using hE) (by simpa only [hC] using hpol)

/-- The fixed first-hit payment along one moving parallel frame. Both the
    frequency and the transverse part of the forcing vary with time. -/
theorem movingGalerkin_firstHit_forcingNorm_payment
    {frame A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {amp forcing : ℝ → X → Fin 3 → ℂ} {n : ℝ → X → Fin 3 → ℝ}
    {ray : ℝ → Fin 3 → ℝ} {speed : ℝ → X → ℝ} {weight : X → ℝ} {aperture M : ℝ → ℝ}
    {a b ν edge upper δ threshold L : ℝ} (hab : a ≤ b) (hν : 0 < ν) (hedge : 0 < edge) (hupper₀ : 0 < upper)
    (hδ : 0 < δ) (hweight : ∀ x, 0 ≤ weight x) (htrace : ∀ t ∈ Icc a b, (A t).trace = 0)
    (hframe₀ : ∀ t ∈ Icc a b, (frame t)ᵀ * frame t = 1)
    (hframeCont : ∀ j i, Continuous fun t => frame t j i)
    (hrayCont : ∀ j, Continuous fun t => ray t j) (hspeed : ∀ x, Continuous fun t => speed t x)
    (hforcing : ∀ x j, Continuous fun t => forcing t x j)
    (hframe : ∀ t ∈ Icc a b, ∀ j (i : Fin 2), HasDerivWithinAt (fun s => frame s j i.castSucc)
      (frame t j (Fin.last 2) * ((frame t)ᵀ * A t * frame t) (Fin.last 2) i.castSucc) (Icc a b) t)
    (hamp : ∀ t ∈ Icc a b, ∀ x j, HasDerivWithinAt (fun s => amp s x j)
      (affineModeRate (A t) (n t x) (amp t x) ν (speed t x) (forcing t x) j) (Icc a b) t)
    (hray : ∀ t ∈ Icc a b, ∀ j, HasDerivWithinAt (fun s => ray s j) (-((A t)ᵀ *ᵥ ray t) j) (Icc a b) t)
    (hray₀ : ∀ t ∈ Icc a b, ray t = affineRayFrequency (ray t) • (fun j => frame t j (Fin.last 2)))
    (hpos : ∀ t ∈ Icc a b, 0 < affineRayFrequency (ray t)) (hM : ∀ t ∈ Icc a b, 0 ≤ M t)
    (hA : ∀ t ∈ Icc a b, ∀ i j, |((frame t)ᵀ * A t * frame t) i j| ≤ M t)
    (hap : ∀ t ∈ Icc a b, 0 ≤ aperture t) (hhalf : ∀ t ∈ Icc a b, aperture t ≤ 1 / 2)
    (hunit : ∀ t ∈ Icc a b, ∀ x, weight x ≠ 0 → (∑ j, n t x j ^ 2) = 1)
    (hcone : ∀ t ∈ Icc a b, ∀ x, weight x ≠ 0 → ∀ j,
      |((frame t)ᵀ *ᵥ n t x) j - (if j = Fin.last 2 then 1 else 0)| ≤ aperture t)
    (hdiv : ∀ t ∈ Icc a b, ∀ x, weight x ≠ 0 → (∑ j, (n t x j : ℂ) * amp t x j) = 0)
    (hband : ∀ t ∈ Icc a b, ∀ x, weight x ≠ 0 → (edge * affineRayFrequency (ray t)) ^ 2 ≤ speed t x ^ 2)
    (hupper : ∀ t ∈ Icc a b, ∀ x, weight x ≠ 0 → Real.sqrt (1 + speed t x ^ 2) ≤ upper * affineRayFrequency (ray t))
    (hcal : ∀ t ∈ Icc a b, 2 * (88 * aperture t * M t) / δ ≤ (ν * edge ^ 2 / 2) * affineRayFrequency (ray t) ^ 2) :
    let freq (t : ℝ) := affineRayFrequency (ray t)
    let C (t : ℝ) := transverseBandCovariance Measure.count weight (fun x => centeredTransverseAmplitude (frame t) (amp t x))
    let I (t : ℝ) := affinePacketInvariant (freq t) (C t)
    let ρ (t : ℝ) := transverseBandForcingNorm Measure.count weight (speed t)
      (fun x => centeredTransverseAmplitude (frame t) (forcing t x))
    let K := (4 * Real.sqrt upper / (Real.sqrt δ * Real.sqrt (Real.sqrt δ))) ^ 2 / (2 * (ν * edge ^ 2))
    (∀ t ∈ Icc a b, 0 < transverseEnergy (C t)) →
    (∀ t ∈ Icc a b, δ ≤ transverseDet (normalizedTransverseCovariance (C t))) →
    threshold ≤ I b →
    L ≤ (∫ t in a..b, (ν * edge ^ 2) * freq t ^ 2) →
    Real.exp (-L) * I a ≤ threshold / 2 →
    threshold / (2 * K) ≤ ∫ t in a..b, Real.exp (-(∫ r in t..b, (ν * edge ^ 2) * freq r ^ 2)) * ρ t ^ 2 := by
  intro freq C I ρ K hE hpol hhit hL hinherit
  have hK : 0 < K := by dsimp [K]; positivity
  have hfreq : Continuous freq :=
    Real.continuous_sqrt.comp (continuous_finset_sum _ fun j _ => (hrayCont j).pow 2)
  have hρ : Continuous ρ := continuous_transverseBandForcingNorm_count (weight := weight) hspeed fun x i =>
    continuous_finset_sum _ fun j _ => (Complex.continuous_ofReal.comp (hframeCont j i.castSucc)).mul (hforcing x j)
  have hinit : 0 ≤ I a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine affinePacketInvariant_firstHit_payment hab hfreq hρ hK ?_ hinit hhit hL hinherit
  intro t ht
  exact hasDerivWithinAt_movingGalerkinInvariant_payment (hframe₀ t ht) (htrace t ht) (hframe t ht) (hamp t ht)
    (hray t ht) (hray₀ t ht) (hpos t ht) (hM t ht) (hA t ht) (hap t ht) (hhalf t ht) hweight (hunit t ht)
    (hcone t ht) (hdiv t ht) (hband t ht) (hupper t ht) hν hedge hδ hupper₀.le (hcal t ht) (hE t ht) (hpol t ht)

/-- A weighted transverse residual payment is bounded by the full physical
    forcing cost on the same interval. -/
theorem intervalIntegral_movingProjectedForcing_le {frame : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {forcing : ℝ → X → Fin 3 → ℂ} {speed : ℝ → X → ℝ} {weight : X → ℝ} {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : Continuous q) (hq₀ : ∀ t ∈ Icc a b, 0 ≤ q t)
    (hweight : ∀ x, 0 ≤ weight x) (hframe : ∀ t ∈ Icc a b, (frame t)ᵀ * frame t = 1)
    (hframeCont : ∀ j i, Continuous fun t => frame t j i)
    (hspeed : ∀ x, Continuous fun t => speed t x) (hforcing : ∀ x j, Continuous fun t => forcing t x j) :
    let ρ (t : ℝ) := transverseBandForcingNorm Measure.count weight (speed t)
      (fun x => centeredTransverseAmplitude (frame t) (forcing t x))
    (∫ t in a..b, Real.exp (-(∫ r in t..b, q r)) * ρ t ^ 2) ≤
      ∫ t in a..b, ∑ x, (weight x / Real.sqrt (1 + speed t x ^ 2)) * ∑ j, ‖forcing t x j‖ ^ 2 := by
  intro ρ
  let E (t : ℝ) := ∑ x, (weight x / Real.sqrt (1 + speed t x ^ 2)) * ∑ j, ‖forcing t x j‖ ^ 2
  have hρ : Continuous ρ := continuous_transverseBandForcingNorm_count (weight := weight) hspeed fun x i =>
    continuous_finset_sum _ fun j _ => (Complex.continuous_ofReal.comp (hframeCont j i.castSucc)).mul (hforcing x j)
  have hE : Continuous E := by
    apply continuous_finset_sum
    intro x _
    apply Continuous.mul
    · exact continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add ((hspeed x).pow 2)))
        (fun t => (Real.sqrt_pos.2 (by positivity : 0 < 1 + speed t x ^ 2)).ne')
    · exact continuous_finset_sum _ fun j _ => (hforcing x j).norm.pow 2
  have hprim (t : ℝ) : HasDerivAt (fun s => ∫ r in b..s, q r) (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable b t)
      (hq.stronglyMeasurableAtFilter volume (𝓝 t)) hq.continuousAt
  have hW : Continuous fun t => Real.exp (-(∫ r in t..b, q r)) := by
    have h : Continuous fun t => ∫ r in b..t, q r := continuous_iff_continuousAt.2 fun t => (hprim t).continuousAt
    simpa only [intervalIntegral.integral_symm (a := b) (b := _), neg_neg] using Real.continuous_exp.comp h
  refine intervalIntegral.integral_mono_on hab ((hW.mul (hρ.pow 2)).intervalIntegrable a b) (hE.intervalIntegrable a b) ?_
  intro t ht
  have hdecay : Real.exp (-(∫ r in t..b, q r)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (intervalIntegral.integral_nonneg ht.2
      (fun r hr => hq₀ r ⟨ht.1.trans hr.1, hr.2⟩)))
  have hproj : ρ t ^ 2 ≤ E t := by
    dsimp only [ρ, E, transverseBandForcingNorm]
    rw [integral_count, Real.sq_sqrt]
    · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (centeredTransverseAmplitude_energy_le (hframe t ht) (forcing t x)) (div_nonneg (hweight x) (Real.sqrt_nonneg _))
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg (hweight x) (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (mul_le_of_le_one_left (sq_nonneg (ρ t)) hdecay).trans hproj

end NavierStokes
