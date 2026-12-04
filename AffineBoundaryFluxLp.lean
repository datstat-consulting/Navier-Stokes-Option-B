import AffineCutoffExhaustion
import AffineTransportWork

/-!
# Spacetime bounds for the affine boundary fluxes

Hölder's inequality gives the boundary budget from `L³` transport and
one-form velocities, pressure paired with velocity in dual exponents,
and `L²` velocity and gradient.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

private theorem basis_norm_le_one (i : Fin 3) : ‖basis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j = i <;> simp [basis, Pi.single_apply, h]

private theorem squaredSpeed_le_norm_sq (w : Space) : squaredSpeed w ≤ 3 * ‖w‖ ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin 3, ‖w‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w i) 2
    _ = _ := by simp [nsmul_eq_mul]

private theorem norm_affineSharp_le_of_frame_bound (A : Space ≃L[ℝ] Space) {C : ℝ} (hC : 0 ≤ C)
    (hInv : ‖A.symm.toContinuousLinearMap‖ ≤ C)
    (hTrans : ‖spatialTranspose A.symm.toContinuousLinearMap‖ ≤ C) (w : Space) :
    ‖affineSharp A w‖ ≤ C ^ 2 * ‖w‖ := by
  let D := A.symm.toContinuousLinearMap
  let T := spatialTranspose D
  change ‖D (T w)‖ ≤ _
  calc
    _ ≤ C * ‖T w‖ := D.le_of_opNorm_le hInv _
    _ ≤ C * (C * ‖w‖) := mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hTrans _) hC
    _ = _ := by ring

/-- Uniform inverse-frame bounds control the physical products in all
    three terms of the boundary budget. -/
theorem affineBoundaryFluxMagnitude_le_of_frame_bound
    {F : ℝ → Space ≃L[ℝ] Space} {W v : Velocity} {p : Pressure} {ν γ C : ℝ}
    (z : Spacetime) (hC : 0 ≤ C)
    (hInv : ‖(F z.2).symm.toContinuousLinearMap‖ ≤ C)
    (hTrans : ‖spatialTranspose (F z.2).symm.toContinuousLinearMap‖ ≤ C) :
    affineBoundaryFluxMagnitude F W v p ν γ z ≤
      ((3 / 2 : ℝ) * C ^ 2) * (‖v z‖ * ‖W z‖ ^ 2) +
      (|γ| * C ^ 2) * (‖W z‖ * |p z|) +
      (9 * |ν| * C ^ 4) * (‖W z‖ * ‖spatialFDeriv W z‖) := by
  let A := (F z.2).symm.toContinuousLinearMap
  let T := spatialTranspose A
  let d (i : Fin 3) := A (basis i)
  have hTW : ‖T (W z)‖ ≤ C * ‖W z‖ := T.le_of_opNorm_le hTrans _
  have hE : affineOneFormEnergy (F z.2) (W z) ≤ ((3 / 2 : ℝ) * C ^ 2) * ‖W z‖ ^ 2 := by
    calc
      _ ≤ (1 / 2 : ℝ) * (3 * ‖T (W z)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (squaredSpeed_le_norm_sq _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (3 * (C * ‖W z‖) ^ 2) := by gcongr
      _ = _ := by ring
  have hsharp : ‖affineSharp (F z.2) (W z)‖ ≤ C ^ 2 * ‖W z‖ := by
    exact norm_affineSharp_le_of_frame_bound (F z.2) hC hInv hTrans (W z)
  have hd (i : Fin 3) : ‖d i‖ ≤ C :=
    (A.le_of_opNorm_le hInv _).trans (mul_le_of_le_one_right hC (basis_norm_le_one i))
  have hgrad (i : Fin 3) : ‖T (spatialFDeriv W z (d i))‖ ≤ C * (‖spatialFDeriv W z‖ * C) := by
    refine (T.le_of_opNorm_le hTrans _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact ((spatialFDeriv W z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _))
  have hdiff : (∑ i : Fin 3, ‖d i‖ * |dotVelocity (T (W z)) (T (spatialFDeriv W z (d i)))|) ≤
      (9 * C ^ 4) * (‖W z‖ * ‖spatialFDeriv W z‖) := by
    calc
      _ ≤ ∑ i : Fin 3, C * (3 * ((C * ‖W z‖) * (C * (‖spatialFDeriv W z‖ * C)))) := by
        apply Finset.sum_le_sum
        intro i _
        have hdot := abs_dotVelocity_le (T (W z)) (T (spatialFDeriv W z (d i)))
        have hb := hdot.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hTW (hgrad i) (norm_nonneg _) (by positivity)) (by norm_num))
        exact mul_le_mul (hd i) hb (abs_nonneg _) hC
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  unfold affineBoundaryFluxMagnitude
  calc
    _ ≤ ‖v z‖ * (((3 / 2 : ℝ) * C ^ 2) * ‖W z‖ ^ 2) +
        |γ| * (C ^ 2 * ‖W z‖ * |p z|) + |ν| * ((9 * C ^ 4) * (‖W z‖ * ‖spatialFDeriv W z‖)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsharp (abs_nonneg _)) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
    _ = _ := by ring

private theorem ae_clm_apply {X E G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure X} {A : X → E →L[ℝ] G} {u : X → E}
    (hA : AEStronglyMeasurable A μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => A x (u x)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hA.prodMk hu)

/-- Raising the index in a uniformly bounded inverse frame preserves the
    spacetime `Lᵖ` bound used for the transport velocity. -/
theorem memLp_and_eLpNorm_affineSharp_le_of_frame_bound {μ : Measure Spacetime}
    {F : ℝ → Space ≃L[ℝ] Space} {W : Velocity} {q : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hA : AEStronglyMeasurable (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) μ)
    (hInv : ∀ᵐ z : Spacetime ∂μ, ‖(F z.2).symm.toContinuousLinearMap‖ ≤ M)
    (hW : MemLp W q μ) :
    let C := max 1 ‖spatialTranspose‖ * M
    MemLp (fun z => affineSharp (F z.2) (W z)) q μ ∧
      eLpNorm (fun z => affineSharp (F z.2) (W z)) q μ ≤ ENNReal.ofReal (C ^ 2) * eLpNorm W q μ := by
  intro C
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hM
  let A (z : Spacetime) := (F z.2).symm.toContinuousLinearMap
  let T (z : Spacetime) := spatialTranspose (A z)
  have hT : AEStronglyMeasurable T μ := spatialTranspose.continuous.comp_aestronglyMeasurable hA
  have hmeas : AEStronglyMeasurable (fun z => affineSharp (F z.2) (W z)) μ := by
    change AEStronglyMeasurable (fun z => A z (T z (W z))) μ
    exact ae_clm_apply hA (ae_clm_apply hT hW.aestronglyMeasurable)
  have hbound : ∀ᵐ z ∂μ, ‖affineSharp (F z.2) (W z)‖ ≤ ‖(C ^ 2 • W) z‖ := by
    filter_upwards [hInv] with z hz
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg C)]
    apply norm_affineSharp_le_of_frame_bound (F z.2) hC ?_ ?_ (W z)
    · exact hz.trans (le_mul_of_one_le_left hM (le_max_left _ _))
    · exact (spatialTranspose.le_opNorm _).trans
        (mul_le_mul (le_max_right _ _) hz (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
  refine ⟨(hW.const_smul (C ^ 2)).mono hmeas hbound, ?_⟩
  have h := eLpNorm_mono_ae (p := q) hbound
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg C)] at h

private theorem aestronglyMeasurable_affineBoundaryFluxMagnitude {μ : Measure Spacetime}
    {F : ℝ → Space ≃L[ℝ] Space} {W v : Velocity} {p : Pressure} {ν γ : ℝ}
    (hA : AEStronglyMeasurable (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) μ)
    (hW : AEStronglyMeasurable W μ) (hv : AEStronglyMeasurable v μ) (hp : AEStronglyMeasurable p μ)
    (hG : AEStronglyMeasurable (spatialFDeriv W) μ) :
    AEStronglyMeasurable (affineBoundaryFluxMagnitude F W v p ν γ) μ := by
  let A (z : Spacetime) := (F z.2).symm.toContinuousLinearMap
  let T (z : Spacetime) := spatialTranspose (A z)
  have hT : AEStronglyMeasurable T μ := spatialTranspose.continuous.comp_aestronglyMeasurable hA
  have hTW := ae_clm_apply hT hW
  have hE : AEStronglyMeasurable (fun z => affineOneFormEnergy (F z.2) (W z)) μ :=
    (continuous_const.mul smooth_squaredSpeed.continuous).comp_aestronglyMeasurable hTW
  have hsharp : AEStronglyMeasurable (fun z => affineSharp (F z.2) (W z)) μ := by
    change AEStronglyMeasurable (fun z => A z (T z (W z))) μ
    exact ae_clm_apply hA hTW
  let b (i : Fin 3) (z : Spacetime) :=
    ‖A z (basis i)‖ * |dotVelocity (T z (W z)) (T z (spatialFDeriv W z (A z (basis i))))|
  have hb (i : Fin 3) : AEStronglyMeasurable (b i) μ := by
    have hd : AEStronglyMeasurable (fun z => A z (basis i)) μ :=
      ae_clm_apply hA aestronglyMeasurable_const
    have hTd := ae_clm_apply hT (ae_clm_apply hG hd)
    have hdot := (continuous_dotVelocity continuous_fst continuous_snd).comp_aestronglyMeasurable (hTW.prodMk hTd)
    simpa only [b, Real.norm_eq_abs] using hd.norm.mul hdot.norm
  have hdiff : AEStronglyMeasurable (fun z => ∑ i : Fin 3, b i z) μ := by
    simpa only [Finset.sum_apply] using Finset.aestronglyMeasurable_sum Finset.univ (fun i _ => hb i)
  have hpress : AEStronglyMeasurable (fun z => ‖affineSharp (F z.2) (W z)‖ * |p z|) μ := by
    simpa only [Real.norm_eq_abs] using hsharp.norm.mul hp.norm
  exact ((hv.norm.mul hE).add (hpress.const_mul |γ|)).add (hdiff.const_mul |ν|)

private theorem normProduct_memLp_and_le {X E G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup G]
    {μ : Measure X} {f : X → E} {g : X → G} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => ‖f x‖ * ‖g x‖) r μ ∧
      eLpNorm (fun x => ‖f x‖ * ‖g x‖) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  refine ⟨hg.norm.mul' hf.norm, ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, eLpNorm_norm] using
    eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r)
      hg.norm.aestronglyMeasurable hf.norm.aestronglyMeasurable

theorem integrable_and_integral_normProduct_le {X E G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup G]
    {μ : Measure X} {f : X → E} {g : X → G} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) μ ∧
      (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  let P (x : X) := ‖f x‖ * ‖g x‖
  obtain ⟨hP, hbound⟩ := normProduct_memLp_and_le (r := 1) hf hg
  refine ⟨memLp_one_iff_integrable.mp hP, ?_⟩
  have hnorm : (∫ x, P x ∂μ) = ∫ x, ‖P x‖ ∂μ := integral_congr_ae
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm)
  calc
    _ = (eLpNorm P 1 μ).toReal := by
      rw [hnorm, eLpNorm_one_eq_lintegral_enorm]
      exact integral_norm_eq_lintegral_enorm hP.aestronglyMeasurable
    _ ≤ _ := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) hbound

/-- The flux budget in the cutoff limit follows from the spacetime norms
    of the velocities, the pressure and the spatial derivative. -/
theorem integrable_and_integral_affineBoundaryFluxMagnitude_le {μ : Measure Spacetime}
    {F : ℝ → Space ≃L[ℝ] Space} {W v : Velocity} {p : Pressure} {ν γ M : ℝ}
    {q r : ℝ≥0∞} [ENNReal.HolderConjugate q r]
    (hM : 0 ≤ M)
    (hA : AEStronglyMeasurable (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) μ)
    (hInv : ∀ᵐ z : Spacetime ∂μ, ‖(F z.2).symm.toContinuousLinearMap‖ ≤ M)
    (hW₃ : MemLp W 3 μ) (hv : MemLp v 3 μ) (hWq : MemLp W q μ) (hp : MemLp p r μ)
    (hW₂ : MemLp W 2 μ) (hG : MemLp (spatialFDeriv W) 2 μ) :
    let C := max 1 ‖spatialTranspose‖ * M
    Integrable (affineBoundaryFluxMagnitude F W v p ν γ) μ ∧
      (∫ z, affineBoundaryFluxMagnitude F W v p ν γ z ∂μ) ≤
        ((3 / 2 : ℝ) * C ^ 2) * ((eLpNorm v 3 μ).toReal * (eLpNorm W 3 μ).toReal ^ 2) +
        (|γ| * C ^ 2) * ((eLpNorm W q μ).toReal * (eLpNorm p r μ).toReal) +
        (9 * |ν| * C ^ 4) * ((eLpNorm W 2 μ).toReal * (eLpNorm (spatialFDeriv W) 2 μ).toReal) := by
  intro C
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hM
  letI : ENNReal.HolderTriple (3 : ℝ≥0∞) 3 (3 / 2) := ⟨by
    rw [← two_mul, ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv]⟩
  letI : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3 / 2) := by
    rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv]
    calc
      _ = (1 + 2 : ℝ≥0∞) * 3⁻¹ := by rw [add_mul, one_mul]
      _ = 1 := by rw [show (1 + 2 : ℝ≥0∞) = 3 by norm_num, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let c₁ := (3 / 2 : ℝ) * C ^ 2
  let c₂ := |γ| * C ^ 2
  let c₃ := 9 * |ν| * C ^ 4
  let f₁ (z : Spacetime) := ‖v z‖ * ‖W z‖ ^ 2
  let f₂ (z : Spacetime) := ‖W z‖ * |p z|
  let f₃ (z : Spacetime) := ‖W z‖ * ‖spatialFDeriv W z‖
  have ⟨hWsq, hWsqBound⟩ := normProduct_memLp_and_le (r := 3 / 2) hW₃ hW₃
  have hbWsq : (eLpNorm (fun z => ‖W z‖ * ‖W z‖) (3 / 2) μ).toReal ≤ (eLpNorm W 3 μ).toReal ^ 2 := by
    rw [pow_two, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hW₃.eLpNorm_lt_top.ne hW₃.eLpNorm_lt_top.ne) hWsqBound
  have hshape (z : Spacetime) : ‖‖W z‖ * ‖W z‖‖ = ‖W z‖ ^ 2 := by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), pow_two]
  obtain ⟨hi₁, hb₁⟩ := integrable_and_integral_normProduct_le hv hWsq
  simp only [hshape] at hi₁ hb₁
  obtain ⟨hi₂, hb₂⟩ := integrable_and_integral_normProduct_le hWq hp
  obtain ⟨hi₃, hb₃⟩ := integrable_and_integral_normProduct_le hW₂ hG
  have hmajor (z : Spacetime) (hz : ‖(F z.2).symm.toContinuousLinearMap‖ ≤ M) :
      affineBoundaryFluxMagnitude F W v p ν γ z ≤ c₁ * f₁ z + c₂ * f₂ z + c₃ * f₃ z := by
    apply affineBoundaryFluxMagnitude_le_of_frame_bound z hC
    · exact hz.trans (le_mul_of_one_le_left hM (le_max_left _ _))
    · exact (spatialTranspose.le_opNorm _).trans
        (mul_le_mul (le_max_right _ _) hz (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
  have hmag : ∀ z : Spacetime, 0 ≤ affineBoundaryFluxMagnitude F W v p ν γ z := by
    intro z
    have hE : 0 ≤ affineOneFormEnergy (F z.2) (W z) :=
      mul_nonneg (by norm_num) (squaredSpeed_nonneg _)
    unfold affineBoundaryFluxMagnitude
    positivity
  have hf₁ : Integrable f₁ μ := hi₁
  have hf₂ : Integrable f₂ μ := hi₂
  have hf₃ : Integrable f₃ μ := hi₃
  have hi₁' : Integrable (fun z => c₁ * f₁ z) μ := hf₁.const_mul c₁
  have hi₂' : Integrable (fun z => c₂ * f₂ z) μ := hf₂.const_mul c₂
  have hi₃' : Integrable (fun z => c₃ * f₃ z) μ := hf₃.const_mul c₃
  have hs : Integrable (fun z => c₁ * f₁ z + c₂ * f₂ z + c₃ * f₃ z) μ := (hi₁'.add hi₂').add hi₃'
  have hh : Integrable (affineBoundaryFluxMagnitude F W v p ν γ) μ := by
    refine hs.mono' (aestronglyMeasurable_affineBoundaryFluxMagnitude hA hW₃.aestronglyMeasurable
      hv.aestronglyMeasurable hp.aestronglyMeasurable hG.aestronglyMeasurable) ?_
    exact hInv.mono fun z hz => by simpa only [Real.norm_of_nonneg (hmag z)] using hmajor z hz
  refine ⟨hh, (integral_mono_ae hh hs (hInv.mono hmajor)).trans ?_⟩
  calc
    _ = (∫ z, c₁ * f₁ z ∂μ) + (∫ z, c₂ * f₂ z ∂μ) + (∫ z, c₃ * f₃ z ∂μ) :=
      (integral_add (hi₁'.add hi₂') hi₃').trans (congrArg (· + _) (integral_add hi₁' hi₂'))
    _ = c₁ * (∫ z, f₁ z ∂μ) + c₂ * (∫ z, f₂ z ∂μ) + c₃ * (∫ z, f₃ z ∂μ) := by
      simp only [integral_const_mul]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (hb₁.trans (mul_le_mul_of_nonneg_left hbWsq ENNReal.toReal_nonneg)) (by positivity))
      (mul_le_mul_of_nonneg_left hb₂ (by positivity))) (mul_le_mul_of_nonneg_left hb₃ (by positivity))

end NavierStokes
