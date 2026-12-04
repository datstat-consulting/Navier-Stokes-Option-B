import AffineOneFormTightness
import TransverseBandCovariance

/-!
# Directional coercivity of the transverse covariance

The covariance of two transverse components is their `L²` Gram matrix.
A lower bound on the determinant of the normalized covariance and a lower
bound on its trace give a lower bound on every unit transverse component.
-/

open MeasureTheory Set
open scoped ComplexOrder ENNReal FourierTransform InnerProductSpace Matrix

namespace NavierStokes

noncomputable def transverseGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : Fin 2 → E) : TransverseCovariance := Matrix.of fun i j => ⟪p i, p j⟫_ℂ

theorem transverseGram_dotProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : Fin 2 → E) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ transverseGram p *ᵥ x = ⟪∑ i, x i • p i, ∑ i, x i • p i⟫_ℂ := by
  rw [sum_inner]
  simp only [dotProduct, Matrix.mulVec, transverseGram, Matrix.of_apply, Pi.star_apply,
    inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum, Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem transverseGram_posSemidef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : Fin 2 → E) : (transverseGram p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · show (transverseGram p)ᴴ = transverseGram p
    ext i j
    simpa only [transverseGram, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def] using
      (inner_conj_symm (𝕜 := ℂ) (p i) (p j))
  · intro x
    rw [transverseGram_dotProduct, inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((‖∑ i, x i • p i‖ : ℝ) : ℂ) ^ 2
    rw [← Complex.ofReal_pow, Complex.nonneg_iff]
    exact ⟨by simp only [Complex.ofReal_re]; positivity, (Complex.ofReal_im _).symm⟩

theorem transverseEnergy_transverseGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : Fin 2 → E) : transverseEnergy (transverseGram p) = ∑ i, ‖p i‖ ^ 2 := by
  rw [transverseEnergy, Matrix.trace_fin_two, Complex.add_re, Fin.sum_univ_two]
  exact congrArg₂ (· + ·)
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (p 0)).symm
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (p 1)).symm

/-- The trace restores the physical size of the normalized covariance
    bound from (F.17). -/
theorem transverseCovariance_quadratic_ge_of_det {C : TransverseCovariance} {δ : ℝ}
    (hC : C.PosSemidef) (hE : 0 < transverseEnergy C) (hδ : δ ≤ transverseDet (normalizedTransverseCovariance C))
    (x : Fin 2 → ℂ) :
    δ * transverseEnergy C * (∑ i, ‖x i‖ ^ 2) ≤ (star x ⬝ᵥ C *ᵥ x).re := by
  have hnorm : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    have hf (i : Fin 2) : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
    simp only [dotProduct, Pi.star_apply, hf, Complex.ofReal_sum]
  have h := (Complex.nonneg_iff.mp ((normalizedTransverseCovariance_coercive hC hE hδ).dotProduct_mulVec_nonneg x)).1
  simp only [normalizedTransverseCovariance, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, hnorm] at h
  simp only [smul_eq_mul, ← Complex.ofReal_inv, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at h
  have hle : δ * (∑ i, ‖x i‖ ^ 2) ≤ (star x ⬝ᵥ C *ᵥ x).re / transverseEnergy C := by
    rw [div_eq_inv_mul]
    exact sub_nonneg.mp h
  calc
    _ = (δ * ∑ i, ‖x i‖ ^ 2) * transverseEnergy C := by ring
    _ ≤ _ := (le_div_iff₀ hE).mp hle

/-- A positive energy floor and determinant threshold control every unit
    transverse component of the packet. -/
theorem sqrt_mul_le_norm_transverseGram_of_det {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : Fin 2 → E) {δ lower : ℝ} (hδ : 0 < δ) (hl : 0 < lower) (henergy : lower ≤ transverseEnergy (transverseGram p))
    (hdet : δ ≤ transverseDet (normalizedTransverseCovariance (transverseGram p)))
    {x : Fin 2 → ℂ} (hx : (∑ i, ‖x i‖ ^ 2) = 1) :
    Real.sqrt (δ * lower) ≤ ‖∑ i, x i • p i‖ := by
  have h := transverseCovariance_quadratic_ge_of_det (transverseGram_posSemidef p) (hl.trans_le henergy) hdet x
  rw [hx, mul_one, transverseGram_dotProduct] at h
  have hnorm : (⟪∑ i, x i • p i, ∑ i, x i • p i⟫_ℂ).re = ‖∑ i, x i • p i‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hnorm] at h
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
  rw [Real.sq_sqrt (mul_nonneg hδ.le hl.le)]
  exact (mul_le_mul_of_nonneg_left henergy hδ.le).trans h

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" => Lp ℂ 2 (volume : Measure V)

/-- The packet covariance in (F.6) and the Gram matrix of the same spatial
    components differ by transpose under the inner-product convention. -/
theorem transverseBandCovariance_fourier_eq_gram_transpose (p : Fin 2 → L²) :
    transverseBandCovariance volume (fun _ => 1) (fun x i => (𝓕 (p i)) x) = (transverseGram p)ᵀ := by
  ext i j
  let F := Lp.fourierTransformₗᵢ V ℂ
  change (∫ x : V, ((1 : ℝ) : ℂ) * (F (p i) x * star (F (p j) x)) ∂(volume : Measure V)) = ⟪p j, p i⟫_ℂ
  rw [← F.inner_map_map (p j) (p i), L2.inner_def]
  simp only [Complex.ofReal_one, one_mul, RCLike.inner_apply, Complex.star_def]
  rfl

theorem transverseBandCovariance_fourier_energy_det (p : Fin 2 → L²) :
    let C := transverseBandCovariance volume (fun _ => 1) (fun x i => (𝓕 (p i)) x)
    transverseEnergy C = transverseEnergy (transverseGram p) ∧
      transverseDet (normalizedTransverseCovariance C) =
        transverseDet (normalizedTransverseCovariance (transverseGram p)) := by
  dsimp only
  rw [transverseBandCovariance_fourier_eq_gram_transpose, transverseDet_normalized, transverseDet_normalized]
  simp only [transverseDet, transverseEnergy, Matrix.det_transpose, Matrix.trace_transpose, and_self]

/-- The two transverse components in an orthonormal frame whose last axis
    is the packet direction. -/
noncomputable def affineTransverseGram (B : V ≃ₗᵢ[ℝ] V) (u : AffinePacketComponents) : TransverseCovariance :=
  transverseGram fun i : Fin 2 => affineDirectionComponent (B (EuclideanSpace.single i.castSucc 1)) u

theorem sqrt_mul_le_norm_affineDirectionComponent_of_det (B : V ≃ₗᵢ[ℝ] V) (u : AffinePacketComponents)
    {δ lower : ℝ} (hδ : 0 < δ) (hl : 0 < lower) (henergy : lower ≤ transverseEnergy (affineTransverseGram B u))
    (hdet : δ ≤ transverseDet (normalizedTransverseCovariance (affineTransverseGram B u)))
    {e : V} (he : ‖e‖ = 1) (hplane : ⟪B (EuclideanSpace.single (Fin.last 2) 1), e⟫_ℝ = 0) :
    Real.sqrt (δ * lower) ≤ ‖affineDirectionComponent e u‖ := by
  let y := B.symm e
  have hBy : B y = e := B.apply_symm_apply e
  have hylast : y (Fin.last 2) = 0 := by
    have h := B.inner_map_map (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) y
    rw [hBy, hplane] at h
    have hcoord : ⟪EuclideanSpace.single (Fin.last 2) (1 : ℝ), y⟫_ℝ = y (Fin.last 2) := by
      simpa only [map_one, one_mul] using
        (EuclideanSpace.inner_single_left (𝕜 := ℝ) (Fin.last 2) 1 y)
    exact hcoord.symm.trans h.symm
  have hyNorm : ‖y‖ = 1 := (B.symm.norm_map e).trans he
  have hy : (∑ i : Fin 2, ‖(y i.castSucc : ℂ)‖ ^ 2) = 1 := by
    have h : (∑ j, ‖y j‖ ^ 2) = 1 := by rw [← EuclideanSpace.norm_sq_eq, hyNorm, one_pow]
    rw [Fin.sum_univ_castSucc (fun j : Fin 3 => ‖y j‖ ^ 2)] at h
    simpa only [hylast, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Complex.norm_real] using h
  have hyExpansion : (∑ i : Fin 2, y i.castSucc • EuclideanSpace.single i.castSucc 1) = y := by
    have h : (∑ j : Fin 3, y j • EuclideanSpace.single j 1) = y := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
    rw [Fin.sum_univ_castSucc (fun j : Fin 3 => y j • EuclideanSpace.single j 1), hylast, zero_smul, add_zero] at h
    exact h
  have hExpansion : (∑ i : Fin 2, y i.castSucc • B (EuclideanSpace.single i.castSucc 1)) = e := calc
    _ = B (∑ i : Fin 2, y i.castSucc • EuclideanSpace.single i.castSucc 1) := by
      simp only [map_sum, map_smul]
    _ = B y := congrArg B hyExpansion
    _ = e := hBy
  have hreadout : (∑ i : Fin 2, (y i.castSucc : ℂ) • affineDirectionComponent (B (EuclideanSpace.single i.castSucc 1)) u) =
      affineDirectionComponent e u := by
    simp_rw [← real_smul_scalarPacketL2]
    rw [← affineDirectionComponent_sum_smul, hExpansion]
  have h := sqrt_mul_le_norm_transverseGram_of_det
    (fun i : Fin 2 => affineDirectionComponent (B (EuclideanSpace.single i.castSucc 1)) u)
    hδ hl henergy hdet hy
  rwa [hreadout] at h

/-- Compact original packets and tight pulled-back packets give (F.38)
    under the determinant thresholds and energy floors on both transverse
    covariances. -/
theorem exists_uniform_affineOneForm_metric_bounds_of_det {ι : Type*}
    {u : ι → AffinePacketComponents} {A : ι → V ≃L[ℝ] V}
    (beforeFrame afterFrame : ι → V ≃ₗᵢ[ℝ] V)
    (hdet : ∀ i, LinearMap.det (A i).toLinearEquiv.toLinearMap = 1)
    (hcompact : IsCompact (closure (range u)))
    {δBefore δAfter EBefore EAfter : ℝ}
    (hδBefore : 0 < δBefore) (hδAfter : 0 < δAfter)
    (hEBefore : 0 < EBefore) (hEAfter : 0 < EAfter)
    (henergyBefore : ∀ i, EBefore ≤ transverseEnergy (affineTransverseGram (beforeFrame i) (u i)))
    (henergyAfter : ∀ i, EAfter ≤ transverseEnergy
      (affineTransverseGram (afterFrame i) (affineOneFormComponents (A i) (hdet i) (u i))))
    (hpolBefore : ∀ i, δBefore ≤ transverseDet (normalizedTransverseCovariance
      (affineTransverseGram (beforeFrame i) (u i))))
    (hpolAfter : ∀ i, δAfter ≤ transverseDet (normalizedTransverseCovariance
      (affineTransverseGram (afterFrame i) (affineOneFormComponents (A i) (hdet i) (u i)))))
    (hspace : ∀ ε > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ i j, (∫ x in {x | R < ‖x‖},
      ‖affineOneFormComponents (A i) (hdet i) (u i) j x‖ ^ 2) < ε)
    (hfreq : ∀ ε > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ i j, (∫ x in {x | R < ‖x‖},
      ‖(𝓕 (affineOneFormComponents (A i) (hdet i) (u i) j)) x‖ ^ 2) < ε) :
    ∃ C ≥ (1 : ℝ),
      (∀ i, ‖(A i).toContinuousLinearMap‖ ≤ C ∧ ‖(A i).symm.toContinuousLinearMap‖ ≤ C) ∧
      ∀ i v, C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ ‖(A i).symm.toContinuousLinearMap.adjoint v‖ ^ 2 ∧
        ‖(A i).symm.toContinuousLinearMap.adjoint v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨C, _, hb⟩ := exists_uniform_affineOneForm_frame_bounds
    (normalBefore := fun i => beforeFrame i (EuclideanSpace.single (Fin.last 2) 1))
    (normalAfter := fun i => afterFrame i (EuclideanSpace.single (Fin.last 2) 1))
    hdet hcompact (Real.sqrt_pos.2 (mul_pos hδBefore hEBefore)) (Real.sqrt_pos.2 (mul_pos hδAfter hEAfter))
    (fun i _ he hplane => sqrt_mul_le_norm_affineDirectionComponent_of_det
      (beforeFrame i) (u i) hδBefore hEBefore (henergyBefore i) (hpolBefore i) he hplane)
    (fun i _ he hplane => sqrt_mul_le_norm_affineDirectionComponent_of_det
      (afterFrame i) (affineOneFormComponents (A i) (hdet i) (u i))
      hδAfter hEAfter (henergyAfter i) (hpolAfter i) he hplane)
    hspace hfreq
  let C' := max 1 C
  have hC' : 1 ≤ C' := le_max_left _ _
  have hb' (i : ι) : ‖(A i).toContinuousLinearMap‖ ≤ C' ∧ ‖(A i).symm.toContinuousLinearMap‖ ≤ C' :=
    ⟨(hb i).1.trans (le_max_right 1 C), (hb i).2.trans (le_max_right 1 C)⟩
  exact ⟨C', hC', hb', fun i v =>
    affineOneFormMetric_bounds_of_frame_bounds (A i) (zero_lt_one.trans_le hC') (hb' i).1 (hb' i).2 v⟩

end NavierStokes
