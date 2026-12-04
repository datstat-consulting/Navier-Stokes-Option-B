import AffineCutoffGradientProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Euclidean Plancherel for affine gradient dissipation

The radial Fourier weight gives the full spatial gradient of a smooth
root-chart velocity. The identity on each time slice passes to the
product measure on the backward strip.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)
private noncomputable abbrev b := EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

section FourierGradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Fourier weight for the sum of the squared Euclidean derivatives. -/
noncomputable def radialFourierGradient (u : L² F) (ξ : V) : F :=
  ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • (𝓕 u) ξ

private theorem norm_sq_sum_fourierGradient (u : L² F) (ξ : V) :
    (∑ i : Fin 3, ‖((2 * Real.pi * Complex.I) * (⟪ξ, b i⟫_ℝ : ℂ)) • (𝓕 u) ξ‖ ^ 2) =
      ‖radialFourierGradient u ξ‖ ^ 2 := by
  have hcoord (i : Fin 3) : ⟪ξ, b i⟫_ℝ = ξ.ofLp i :=
    (real_inner_comm _ _).trans ((b.repr_apply_apply ξ i).symm.trans (EuclideanSpace.basisFun_repr (Fin 3) ℝ ξ i))
  have hp : ‖(Real.pi : ℂ)‖ = Real.pi := Complex.norm_of_nonneg Real.pi_pos.le
  calc
    _ = ∑ i : Fin 3, (2 * Real.pi) ^ 2 * ‖(𝓕 u) ξ‖ ^ 2 * ‖ξ.ofLp i‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord i, norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, hp, Complex.norm_real]
      norm_num [Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    _ = ‖radialFourierGradient u ξ‖ ^ 2 := by
      rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, radialFourierGradient, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      ring

set_option maxHeartbeats 800000 in
/-- A radial Fourier gradient in `L²` represents three distributional
    derivatives, with exact equality of the total squared norms. -/
theorem exists_L2_gradient_of_radialFourierGradient (u : L² F) (hu : MemLp (radialFourierGradient u) 2 volume) :
    ∃ G : Fin 3 → L² F,
      (∀ i, LineDeriv.lineDerivOp (b i) (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution (G i)) ∧
      (∑ i, ‖G i‖ ^ 2) = ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2 := by
  let c : ℂ := 2 * Real.pi * Complex.I
  let q (i : Fin 3) : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ (b i))
  have hq (i : Fin 3) (ξ : V) : q i ξ = (⟪ξ, b i⟫_ℝ : ℂ) := by
    change (⟪b i, ξ⟫_ℝ : ℂ) = _
    rw [real_inner_comm]
  let z (i : Fin 3) (ξ : V) := (c * q i ξ) • (𝓕 u) ξ
  have hsum (ξ : V) : (∑ i, ‖z i ξ‖ ^ 2) = ‖radialFourierGradient u ξ‖ ^ 2 := by
    simpa only [z, c, hq] using norm_sq_sum_fourierGradient u ξ
  have hz (i : Fin 3) : MemLp (z i) 2 volume := by
    refine hu.mono ((continuous_const.mul (q i).continuous).aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 u))) ?_
    exact Eventually.of_forall fun ξ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((Finset.single_le_sum (fun j _ => sq_nonneg ‖z j ξ‖) (Finset.mem_univ i)).trans_eq (hsum ξ))
  let G (i : Fin 3) : L² F := 𝓕⁻ ((hz i).toLp (z i))
  refine ⟨G, ?_, ?_⟩
  · intro i
    have hfourier : 𝓕 (LineDeriv.lineDerivOp (b i) (Lp.toTemperedDistribution u)) =
        Lp.toTemperedDistribution ((hz i).toLp (z i)) := by
      rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq]
      rw [show (fun ξ => (⟪ξ, b i⟫_ℝ : ℂ)) = q i from funext fun ξ => (hq i ξ).symm]
      ext φ
      change c • (TemperedDistribution.smulLeftCLM F (q i) (Lp.toTemperedDistribution (𝓕 u))) φ =
        Lp.toTemperedDistribution ((hz i).toLp (z i)) φ
      rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply (q i).hasTemperateGrowth, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [(hz i).coeFn_toLp] with ξ hξ
      rw [hξ]
      change c • ((q i ξ * φ ξ) • (𝓕 u) ξ) = φ ξ • ((c * q i ξ) • (𝓕 u) ξ)
      simp only [smul_smul]
      congr 1
      ring
    have hFG : (𝓕 (G i) : L² F) = (hz i).toLp (z i) := FourierInvPair.fourier_fourierInv_eq _
    rw [← hFG, ← Lp.fourier_toTemperedDistribution_eq] at hfourier
    simpa only [FourierPair.fourierInv_fourier_eq] using congrArg (fun v : 𝓢'(V, F) => 𝓕⁻ v) hfourier
  · have hi (i : Fin 3) : ‖G i‖ ^ 2 = ∫ ξ, ‖z i ξ‖ ^ 2 := by
      change ‖(Lp.fourierTransformₗᵢ V F).symm ((hz i).toLp (z i))‖ ^ 2 = _
      rw [LinearIsometryEquiv.norm_map, ← integral_sq_norm_lp_eq]
      exact integral_congr_ae ((hz i).coeFn_toLp.mono fun _ hx => congrArg (fun a : F => ‖a‖ ^ 2) hx)
    simp_rw [hi]
    rw [← integral_finset_sum Finset.univ (fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hz i).aestronglyMeasurable).mp (hz i))]
    exact integral_congr_ae (Eventually.of_forall hsum)

end FourierGradient

set_option maxHeartbeats 650000 in
private theorem ae_fderiv_eq_of_smooth_L2_representative {F : Type*} [NormedAddCommGroup F]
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

private theorem norm_sq_affineGradientRows (g : SpatialGradientTensor) :
    (∑ i, ‖affineGradientRow i g‖ ^ 2) = ‖g‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq g, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ => r ^ 2) (Complex.norm_real (g.ofLp (i, j)))

set_option maxHeartbeats 900000 in
/-- The radial Fourier gradient of a smooth affine velocity snapshot has
    the same energy as its real physical gradient tensor. -/
theorem integrable_and_integral_spatialGradientTensor_eq_radialFourierGradient
    {w : Velocity} (hw : ContDiff ℝ ∞ w) (t : ℝ) {u : AffinePacketVectorL2}
    (hrep : ∀ᵐ x ∂volume, u x = complexAffineVelocity (w (chart x, t)))
    (hweight : MemLp (radialFourierGradient u) 2 volume) :
    Integrable (fun x : Space => ‖spatialGradientTensor (spatialFDeriv w (x, t))‖ ^ 2) volume ∧
      (∫ x : Space, ‖spatialGradientTensor (spatialFDeriv w (x, t))‖ ^ 2) =
        ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2 := by
  let f (x : V) := complexAffineVelocity (w (chart x, t))
  let e (x : Space) := ‖spatialGradientTensor (spatialFDeriv w (x, t))‖ ^ 2
  let tower : IsScalarTower ℝ ℂ (EuclideanSpace ℂ (Fin 3)) := ⟨fun a c v => by
    apply PiLp.ext
    intro j
    exact smul_assoc a c (v j)⟩
  have hf : ContDiff ℝ ∞ f := contDiff_chartVelocity hw t
  obtain ⟨G, hG, hnorm⟩ := exists_L2_gradient_of_radialFourierGradient u hweight
  have hrow (i : Fin 3) : ∀ᵐ x ∂volume,
      affineGradientRow i (spatialGradientTensor (spatialFDeriv w (chart x, t))) = G i x := by
    have h := @ae_fderiv_eq_of_smooth_L2_representative (EuclideanSpace ℂ (Fin 3))
      _ _ _ tower f (hf.of_le (by simp)) (b i) u (G i) hrep (hG i)
    refine h.mono fun x hx => ?_
    rw [← lineDeriv_chartVelocity_eq_gradientRow hw t]
    change lineDeriv ℝ f x (b i) = _
    rw [(hf.differentiable (by simp) x).lineDeriv_eq_fderiv]
    exact hx
  have hae : ∀ᵐ x ∂volume, (∑ i, ‖G i x‖ ^ 2) = e (chart x) := by
    filter_upwards [ae_all_iff.mpr hrow] with x hx
    change (∑ i, ‖G i x‖ ^ 2) = ‖spatialGradientTensor (spatialFDeriv w (chart x, t))‖ ^ 2
    rw [← norm_sq_affineGradientRows]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]
  have hInt (i : Fin 3) : Integrable (fun x => ‖G i x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (G i))).mp (Lp.memLp (G i))
  have hI : Integrable (e ∘ chart) volume := (integrable_finset_sum Finset.univ (fun i _ => hInt i)).congr hae
  have he : Continuous e := (spatialGradientTensor.continuous.comp
    ((contDiff_spatialFDeriv hw).continuous.comp (continuous_id.prodMk continuous_const))).norm.pow 2
  have hchart : MeasurePreserving (chart : V → Space) volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  refine ⟨(hchart.integrable_comp he.aestronglyMeasurable).mp hI, ?_⟩
  change (∫ x, e x) = _
  rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding e,
    ← integral_congr_ae hae, integral_finset_sum Finset.univ (fun i _ => hInt i)]
  simpa only [integral_sq_norm_lp_eq] using hnorm

set_option maxHeartbeats 720000 in
/-- Pass the snapshot Plancherel identity to the spacetime measure used
    in the stripwise gradient extraction. -/
theorem memLp_and_integral_spatialGradientTensor_eq_radialFourierGradient
    {w : Velocity} (hw : ContDiff ℝ ∞ w) {s t : ℝ} {u : ℝ → AffinePacketVectorL2}
    (hrep : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc s t), ∀ᵐ x ∂volume,
      u r x = complexAffineVelocity (w (chart x, r)))
    (hweight : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc s t), MemLp (radialFourierGradient (u r)) 2 volume)
    (henergy : Integrable (fun r => ∫ ξ, ‖radialFourierGradient (u r) ξ‖ ^ 2)
      ((volume : Measure ℝ).restrict (Ioc s t))) :
    let μ := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc s t))
    let grad (z : Spacetime) := spatialGradientTensor (spatialFDeriv w z)
    MemLp grad 2 μ ∧ (∫ z, ‖grad z‖ ^ 2 ∂μ) =
      ∫ r in Ioc s t, ∫ ξ, ‖radialFourierGradient (u r) ξ‖ ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioc s t)
  let grad (z : Spacetime) := spatialGradientTensor (spatialFDeriv w z)
  let e (z : Spacetime) := ‖grad z‖ ^ 2
  have hg : Continuous grad := spatialGradientTensor.continuous.comp (contDiff_spatialFDeriv hw).continuous
  have he : Continuous e := hg.norm.pow 2
  have hslice : ∀ᵐ r ∂μ, Integrable (fun x : Space => e (x, r)) volume ∧
      (∫ x : Space, e (x, r)) = ∫ ξ, ‖radialFourierGradient (u r) ξ‖ ^ 2 := by
    filter_upwards [hrep, hweight] with r hr hnorm
    exact integrable_and_integral_spatialGradientTensor_eq_radialFourierGradient hw r hr hnorm
  have hEs : Integrable (fun r => ∫ x : Space, ‖e (x, r)‖) μ := henergy.congr (hslice.mono fun r h => by
    change (∫ ξ, ‖radialFourierGradient (u r) ξ‖ ^ 2) = ∫ x : Space, ‖e (x, r)‖
    rw [← h.2]
    exact integral_congr_ae (Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).symm))
  have hI : Integrable (e ∘ Prod.swap) (μ.prod (volume : Measure Space)) :=
    (integrable_prod_iff (he.comp continuous_swap).aestronglyMeasurable).mpr ⟨hslice.mono fun _ h => h.1, hEs⟩
  have hIs : Integrable e ((volume : Measure Space).prod μ) := hI.swap
  change MemLp grad 2 ((volume : Measure Space).prod μ) ∧ (∫ z, e z ∂(volume : Measure Space).prod μ) = _
  refine ⟨(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hIs, ?_⟩
  rw [integral_prod_symm _ hIs]
  exact integral_congr_ae (hslice.mono fun _ h => h.2)

/-- The spectral strip bounds supply the tensor integrability and the
    dissipation budget used in the diagonal gradient extraction. -/
theorem strip_dissipation_bounds_of_radialFourierGradient
    {w : ℕ → Velocity} (hw : ∀ n, ContDiff ℝ ∞ (w n)) {u : ℕ → ℝ → AffinePacketVectorL2}
    (hrep : ∀ n t, t ≤ 0 → ∀ᵐ x ∂volume, u n t x = complexAffineVelocity (w n (chart x, t)))
    (hweight : ∀ n k : ℕ, ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0),
      MemLp (radialFourierGradient (u n r)) 2 volume)
    (hi : ∀ n k : ℕ, Integrable (fun r => ∫ ξ, ‖radialFourierGradient (u n r) ξ‖ ^ 2)
      ((volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0)))
    {C : ℕ → ℝ} (hbound : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ r in Ioc (-(k : ℝ)) 0, ∫ ξ, ‖radialFourierGradient (u n r) ξ‖ ^ 2) ≤ C k) :
    (∀ n k : ℕ, MemLp (fun z => spatialGradientTensor (spatialFDeriv (w n) z)) 2
      ((volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0)))) ∧
    ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ z, ‖spatialGradientTensor (spatialFDeriv (w n) z)‖ ^ 2
        ∂(volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0))) ≤ C k := by
  have h (n k : ℕ) := memLp_and_integral_spatialGradientTensor_eq_radialFourierGradient (hw n)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hrep n r hr.2) (hweight n k) (hi n k)
  exact ⟨fun n k => (h n k).1, fun k => (hbound k).mono fun n hn => (h n k).2.trans_le hn⟩

end NavierStokes
