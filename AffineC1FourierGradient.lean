import AffineFourierDissipation

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)
private noncomputable abbrev b := EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 650000 in
private theorem ae_fderiv_eq_of_C1_L2 {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [IsScalarTower ℝ ℂ F]
    {f : V → F} (hf : ContDiff ℝ 1 f) (d : V)
    {u G : L² F} (hu : (u : V → F) =ᵐ[volume] f)
    (hG : LineDeriv.lineDerivOp d (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution G) :
    (fun x => fderiv ℝ f x d) =ᵐ[volume] (G : V → F) := by
  have hdf : Continuous (fun x => fderiv ℝ f x d) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply ae_eq_of_integral_contDiff_smul_eq hdf.locallyIntegrable ((Lp.memLp G).locallyIntegrable (by norm_num))
  intro p hp hpc
  have hp₁ : ContDiff ℝ 1 p := hp.of_le (by simp)
  have hdp : Continuous (fun x => fderiv ℝ p x d) :=
    (hp₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fun x => p x • fderiv ℝ f x d) volume :=
    (hp.continuous.smul hdf).integrable_of_hasCompactSupport hpc.smul_right
  have hj : Integrable (fun x => fderiv ℝ p x d • f x) volume :=
    (hdp.smul hf.continuous).integrable_of_hasCompactSupport (hpc.fderiv_apply ℝ d).smul_right
  have hpf : Integrable (fun x => p x • f x) volume :=
    (hp.continuous.smul hf.continuous).integrable_of_hasCompactSupport hpc.smul_right
  let φ := (hpc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hp)
  have hφ (x : V) : φ x = (p x : ℂ) := rfl
  have hφ' (x : V) : LineDeriv.lineDerivOp d φ x = (fderiv ℝ p x d : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (fun y => (p y : ℂ)) x d = _
    exact congrArg (fun A : V →L[ℝ] ℂ => A d)
      (Complex.ofRealCLM.hasFDerivAt.comp x (hp.differentiable (by simp) x).hasFDerivAt).fderiv
  have htest := congrArg (fun w : 𝓢'(V, F) => w φ) hG
  change (LineDeriv.lineDerivOp d (Lp.toTemperedDistribution u)) φ = Lp.toTemperedDistribution G φ at htest
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at htest
  have hsmul (a : ℝ) (z : F) : (a : ℂ) • z = a • z := by
    simpa only [Complex.real_smul, mul_one, one_smul] using (smul_assoc a (1 : ℂ) z)
  calc
    _ = -∫ x, fderiv ℝ p x d • f x :=
      integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := ContinuousLinearMap.lsmul ℝ ℝ)
        hj hi hpf (fun x _ => hp.differentiable (by simp) x) (fun x _ => hf.differentiable one_ne_zero x)
    _ = ∫ x, (-LineDeriv.lineDerivOp d φ) x • u x := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx, SchwartzMap.neg_apply, hφ', neg_smul, hsmul]
    _ = ∫ x, φ x • G x := htest
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
      change φ x • G x = p x • G x
      exact congrArg (fun c : ℂ => c • G x) (hφ x) |>.trans (hsmul (p x) (G x)))

private noncomputable def toComplex : Space →L[ℝ] C³ :=
  ({ toFun := complexAffineVelocity
     map_add' := by
       intro u v
       apply PiLp.ext
       intro j
       exact Complex.ofReal_add (u j) (v j)
     map_smul' := by
       intro c u
       apply PiLp.ext
       intro j
       change Complex.ofReal (c * u j) = c • Complex.ofReal (u j)
       rw [Complex.ofReal_mul, Complex.real_smul] } : Space →ₗ[ℝ] C³).toContinuousLinearMap

private theorem norm_sq_gradientRows (g : SpatialGradientTensor) :
    (∑ i, ‖affineGradientRow i g‖ ^ 2) = ‖g‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq g, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ => r ^ 2) (Complex.norm_real (g.ofLp (i, j)))

set_option maxHeartbeats 1000000 in
/-- Plancherel identifies the radial Fourier gradient of a C¹ snapshot
    with the Euclidean tensor of its physical gradient. -/
theorem integrable_and_integral_gradientTensor_eq_radialFourierGradient_C1
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) {u : AffinePacketVectorL2}
    (hrep : ∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ (chart x)))
    (hweight : MemLp (radialFourierGradient u) 2 volume) :
    Integrable (fun x : Space => ‖spatialGradientTensor (fderiv ℝ Ψ x)‖ ^ 2) volume ∧
      (∫ x : Space, ‖spatialGradientTensor (fderiv ℝ Ψ x)‖ ^ 2) =
        ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2 := by
  let f (x : V) := complexAffineVelocity (Ψ (chart x))
  let e (x : Space) := ‖spatialGradientTensor (fderiv ℝ Ψ x)‖ ^ 2
  let tower : IsScalarTower ℝ ℂ C³ := ⟨fun a c v => by
    apply PiLp.ext
    intro j
    exact smul_assoc a c (v j)⟩
  have hf : ContDiff ℝ 1 f := toComplex.contDiff.comp (hΨ.comp chart.toContinuousLinearMap.contDiff)
  have hdf (x : V) (i : Fin 3) : fderiv ℝ f x (b i) =
      affineGradientRow i (spatialGradientTensor (fderiv ℝ Ψ (chart x))) := by
    have hd : HasFDerivAt f (toComplex.comp ((fderiv ℝ Ψ (chart x)).comp chart.toContinuousLinearMap)) x :=
      toComplex.hasFDerivAt.comp x (((hΨ.differentiable one_ne_zero (chart x)).hasFDerivAt).comp x chart.hasFDerivAt)
    rw [hd.fderiv]
    change complexAffineVelocity (fderiv ℝ Ψ (chart x) (chart (b i))) = _
    have hb : chart (b i) = basis i := by rw [EuclideanSpace.basisFun_apply]; rfl
    rw [hb]
    apply PiLp.ext
    intro j
    change ((fderiv ℝ Ψ (chart x) (basis i)) j : ℂ) =
      ((spatialGradientTensor (fderiv ℝ Ψ (chart x))).ofLp (i, j) : ℂ)
    rw [spatialGradientTensor_apply]
  obtain ⟨G, hG, hnorm⟩ := exists_L2_gradient_of_radialFourierGradient u hweight
  have hrow (i : Fin 3) : ∀ᵐ x ∂volume,
      affineGradientRow i (spatialGradientTensor (fderiv ℝ Ψ (chart x))) = G i x := by
    have h := @ae_fderiv_eq_of_C1_L2 C³ _ _ _ tower f hf (b i) u (G i) hrep (hG i)
    exact h.mono fun x hx => (hdf x i).symm.trans hx
  have hae : ∀ᵐ x ∂volume, (∑ i, ‖G i x‖ ^ 2) = e (chart x) := by
    filter_upwards [ae_all_iff.mpr hrow] with x hx
    change (∑ i, ‖G i x‖ ^ 2) = ‖spatialGradientTensor (fderiv ℝ Ψ (chart x))‖ ^ 2
    rw [← norm_sq_gradientRows]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]
  have hInt (i : Fin 3) : Integrable (fun x => ‖G i x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (G i))).mp (Lp.memLp (G i))
  have hI : Integrable (e ∘ chart) volume := (integrable_finset_sum Finset.univ (fun i _ => hInt i)).congr hae
  have he : Continuous e := (spatialGradientTensor.continuous.comp (hΨ.continuous_fderiv one_ne_zero)).norm.pow 2
  have hchart : MeasurePreserving (chart : V → Space) volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  refine ⟨(hchart.integrable_comp he.aestronglyMeasurable).mp hI, ?_⟩
  change (∫ x, e x) = _
  rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding e,
    ← integral_congr_ae hae, integral_finset_sum Finset.univ (fun i _ => hInt i)]
  simpa only [integral_sq_norm_lp_eq] using hnorm

set_option maxHeartbeats 1500000 in
/-- For a smooth velocity representative, the radial Fourier gradient
    bounds the (L^2) norm of its actual spatial derivative. -/
theorem integrable_and_integral_fderiv_normSq_le_radialFourierGradient_C1
    {f : V → C³} (hf : ContDiff ℝ 1 f) {u : AffinePacketVectorL2}
    (hrep : (u : V → C³) =ᵐ[volume] f)
    (hweight : MemLp (radialFourierGradient u) 2 volume) :
    Integrable (fun x : V => ‖fderiv ℝ f x‖ ^ 2) volume ∧
      (∫ x : V, ‖fderiv ℝ f x‖ ^ 2) ≤ 3 * ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2 := by
  let tower : IsScalarTower ℝ ℂ C³ := ⟨fun a c v => by
    apply PiLp.ext
    intro j
    exact smul_assoc a c (v j)⟩
  obtain ⟨G, hG, hnorm⟩ := exists_L2_gradient_of_radialFourierGradient u hweight
  have hrow (i : Fin 3) := @ae_fderiv_eq_of_C1_L2 C³ _ _ _ tower f hf (b i) u (G i) hrep (hG i)
  have hOp (D : V →L[ℝ] C³) : ‖D‖ ≤ ∑ i : Fin 3, ‖D (b i)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    intro y
    have hrepr : (∑ i : Fin 3, y i • b i) = y := b.sum_repr y
    have hy (i : Fin 3) : ‖y i‖ ≤ ‖y‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq y]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖y k‖) (Finset.mem_univ i)
    calc
      ‖D y‖ = ‖D (∑ i : Fin 3, y i • b i)‖ := congrArg (fun v => ‖D v‖) hrepr.symm
      _ = ‖∑ i : Fin 3, y i • D (b i)‖ := by simp only [map_sum, map_smul]
      _ ≤ ∑ i : Fin 3, ‖y i • D (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 3, ‖D (b i)‖ * ‖y‖ := by
        apply Finset.sum_le_sum
        intro i _
        have hscalar : (y i : ℝ) • D (b i) = (y i : ℂ) • D (b i) := by
          apply PiLp.ext
          intro k
          exact Complex.real_smul
        rw [hscalar, norm_smul, Complex.norm_real, mul_comm ‖D (b i)‖]
        exact mul_le_mul_of_nonneg_right (hy i) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have hdom : ∀ᵐ x ∂volume, ‖fderiv ℝ f x‖ ^ 2 ≤ 3 * ∑ i : Fin 3, ‖G i x‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr hrow] with x hx
    have h := hOp (fderiv ℝ f x)
    simp only [hx] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun _ => (1 : ℝ)) (fun i => ‖G i x‖)
  have hI (i : Fin 3) : Integrable (fun x : V => ‖G i x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (G i))).mp (Lp.memLp (G i))
  have hmajor : Integrable (fun x : V => 3 * ∑ i : Fin 3, ‖G i x‖ ^ 2) volume :=
    (integrable_finset_sum Finset.univ (fun i _ => hI i)).const_mul 3
  have hF : Integrable (fun x : V => ‖fderiv ℝ f x‖ ^ 2) volume := by
    apply hmajor.mono' ((hf.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
    filter_upwards [hdom] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hF, (integral_mono_ae hF hmajor hdom).trans_eq ?_⟩
  rw [integral_const_mul, integral_finset_sum Finset.univ (fun i _ => hI i)]
  simp only [integral_sq_norm_lp_eq, hnorm]

end NavierStokes
