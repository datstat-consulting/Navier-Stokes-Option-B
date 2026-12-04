import AffineBesselDirection
import AffineBesselPullback
import AntiWickExpandingDiffusion

/-!
# The diffusion commutator in Fourier Sobolev coordinates

Each direction contributes a derivative of the localized signal and a
localized derivative of the signal. The two terms are bounded from the
positive order-one coordinate to the negative order-`σ` coordinate.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => SignalL2 V
local notation "vol" => (volume : Measure V)
local notation "D" => LineDeriv.lineDerivOp

local instance : IsScalarTower ℝ ℂ S := IsScalarTower.restrictScalars ℝ ℂ S

private theorem complexScalarTower : IsScalarTower ℝ ℂ ℂ :=
  IsScalarTower.restrictScalars ℝ ℂ ℂ

private noncomputable abbrev scalarBesselFlux :=
  @besselDirectionalFlux ℂ _ _ _ complexScalarTower

private noncomputable abbrev scalarBesselDerivative :=
  @physicalBesselDirectionalDerivative ℂ _ _ _ complexScalarTower

private noncomputable abbrev scalarBesselValue :=
  @physicalFourierSobolevCLM ℂ _ _ _ complexScalarTower

private noncomputable abbrev scalarNegativeSnapshot :=
  @negativeBesselSnapshotCLM ℂ _ _ _ complexScalarTower

private noncomputable abbrev direction (A : V ≃L[ℝ] V) (i : Fin 3) : V :=
  A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)

private noncomputable def maskDerivativeConstant : ℝ :=
  Classical.choose exists_abs_affineExpandingAntiWickPositionDerivative_le

private theorem maskDerivativeConstant_pos : 0 < maskDerivativeConstant :=
  (Classical.choose_spec exists_abs_affineExpandingAntiWickPositionDerivative_le).1

private theorem abs_maskDerivative_le (A : V ≃L[ℝ] V) (m : ℕ) (i : Fin 3) (z : V × V) :
    |affineExpandingAntiWickPositionDerivative A m (direction A i) z| ≤
      maskDerivativeConstant / antiWickMaskRadius m := by
  have h := (Classical.choose_spec exists_abs_affineExpandingAntiWickPositionDerivative_le).2
    A m (direction A i) z
  rwa [A.apply_symm_apply, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one] at h

private theorem maskDerivativeBound_pos (m : ℕ) :
    0 < maskDerivativeConstant / antiWickMaskRadius m :=
  div_pos maskDerivativeConstant_pos (pow_pos (by norm_num) _)

private noncomputable def maskDerivativeOperator (A : V ≃L[ℝ] V) (m : ℕ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (i : Fin 3) : S →L[ℂ] S :=
  boundedShortTimeAntiWick ψ hψ (affineExpandingAntiWickPositionDerivative A m (direction A i))
    (measurable_affineExpandingAntiWickPositionDerivative A m (direction A i))
    (maskDerivativeBound_pos m) (abs_maskDerivative_le A m i)

private theorem norm_maskDerivativeOperator_le (A : V ≃L[ℝ] V) (m : ℕ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (i : Fin 3) :
    ‖maskDerivativeOperator A m ψ hψ i‖ ≤ maskDerivativeConstant / antiWickMaskRadius m := by
  let T := maskDerivativeOperator A m ψ hψ i
  apply ContinuousLinearMap.opNorm_le_bound _ (maskDerivativeBound_pos m).le
  intro u
  have h := norm_inner_boundedShortTimeAntiWick_le ψ hψ
    (affineExpandingAntiWickPositionDerivative A m (direction A i))
    (measurable_affineExpandingAntiWickPositionDerivative A m (direction A i))
    (maskDerivativeBound_pos m) (abs_maskDerivative_le A m i) u (T u)
  change ‖⟪T u, T u⟫_ℂ‖ ≤ maskDerivativeConstant / antiWickMaskRadius m * ‖u‖ * ‖T u‖ at h
  rw [inner_self_eq_norm_sq_to_K] at h
  change ‖(↑‖T u‖ : ℂ) ^ 2‖ ≤ _ at h
  rw [norm_pow, Complex.norm_of_nonneg (norm_nonneg (T u))] at h
  change ‖T u‖ ≤ _
  rcases eq_or_lt_of_le (norm_nonneg (T u)) with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (maskDerivativeBound_pos m).le (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hpos

private noncomputable def diffusionCommutatorDirection (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (i : Fin 3) : S →L[ℝ] S :=
  let B := (maskDerivativeOperator A m ψ hψ i).restrictScalars ℝ
  let d := direction A i
  (scalarBesselFlux σ hσ d).comp (B.comp (scalarBesselValue 1 zero_le_one)) +
    (scalarNegativeSnapshot σ (zero_le_one.trans hσ)).comp
      (B.comp (scalarBesselDerivative 1 le_rfl d))

/-- The commutator from order (1) to order (-σ), in the coordinates
    used for the weak affine momentum equation. -/
noncomputable def affineExpandingBesselDiffusion (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) : S →L[ℝ] S :=
  ∑ i : Fin 3, diffusionCommutatorDirection σ hσ A m ψ hψ i

private theorem diffusionCommutatorDirection_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (m : ℕ) (ψ f g : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (i : Fin 3) {u v : S}
    (hu : RepresentsFourierSobolev 1 (f.toLp 2 vol) u)
    (hv : RepresentsFourierSobolev σ (g.toLp 2 vol) v) :
    let Q := shortTimeAntiWick ψ hψ (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
    let d := direction A i
    (⟪diffusionCommutatorDirection σ hσ A m ψ hψ i u, v⟫_ℂ).re =
      (⟪Q (f.toLp 2 vol), (D d (D d g)).toLp 2 vol⟫_ℂ -
        ⟪Q ((D d (D d f)).toLp 2 vol), g.toLp 2 vol⟫_ℂ).re := by
  let B := maskDerivativeOperator A m ψ hψ i
  let d := direction A i
  have hval : scalarBesselValue 1 zero_le_one u = f.toLp 2 vol :=
    (hu.eq_physical zero_le_one).symm
  have hder : scalarBesselDerivative 1 le_rfl d u = (D d f).toLp 2 vol :=
    @physicalBesselDirectionalDerivative_schwartz ℂ _ _ _ complexScalarTower 1 le_rfl d f u hu
  have heq := shortTimeAntiWick_secondOrder_commutator ψ f g hψ d d (affineExpandingAntiWickMask A m)
    (affineExpandingAntiWickPositionDerivative A m d) (affineExpandingAntiWickPositionDerivative A m d)
    (measurable_affineExpandingAntiWickMask A m)
    (measurable_affineExpandingAntiWickPositionDerivative A m d)
    (measurable_affineExpandingAntiWickPositionDerivative A m d)
    (abs_affineExpandingAntiWickMask_le A m)
    (maskDerivativeBound_pos m) (maskDerivativeBound_pos m)
    (abs_maskDerivative_le A m i) (abs_maskDerivative_le A m i)
    (isWeak_affineExpandingAntiWickPositionDerivative A m d)
    (isWeak_affineExpandingAntiWickPositionDerivative A m d)
  change (⟪scalarBesselFlux σ hσ d (B (scalarBesselValue 1 zero_le_one u)) +
    scalarNegativeSnapshot σ (zero_le_one.trans hσ) (B (scalarBesselDerivative 1 le_rfl d u)), v⟫_ℂ).re = _
  rw [hval, hder, inner_add_left, Complex.add_re,
    @real_inner_besselDirectionalFlux_schwartz ℂ _ _ _ complexScalarTower σ hσ d _ g v hv,
    @negativeBesselSnapshotCLM_apply ℂ _ _ _ complexScalarTower,
    @inner_eq_of_opposite_fourierSobolevCoordinates ℂ _ _ _ complexScalarTower _ _ _ _ _ hv
      (represents_negativeBesselSnapshot σ (zero_le_one.trans hσ) _)]
  simpa only [Complex.add_re, Complex.neg_re] using (congrArg Complex.re heq).symm

/-- The bounded operator agrees with the physical weak commutator on
    every pair of Schwartz signals in their respective coordinates. -/
theorem affineExpandingBesselDiffusion_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (m : ℕ) (ψ f g : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) {u v : S}
    (hu : RepresentsFourierSobolev 1 (f.toLp 2 vol) u)
    (hv : RepresentsFourierSobolev σ (g.toLp 2 vol) v) :
    let Q := shortTimeAntiWick ψ hψ (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
    (⟪affineExpandingBesselDiffusion σ hσ A m ψ hψ u, v⟫_ℂ).re =
      (⟪Q (f.toLp 2 vol), (affineSchwartzDiffusion A g).toLp 2 vol⟫_ℂ -
        ⟪Q ((affineSchwartzDiffusion A f).toLp 2 vol), g.toLp 2 vol⟫_ℂ).re := by
  let Q := shortTimeAntiWick ψ hψ (affineExpandingAntiWickMask A m)
    (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
  let T := SchwartzMap.toLpCLM ℂ ℂ 2 vol
  have hsum (w : 𝓢(V, ℂ)) : T (affineSchwartzDiffusion A w) =
      ∑ i : Fin 3, T (D (direction A i) (D (direction A i) w)) :=
    map_sum T _ _
  change (⟪affineExpandingBesselDiffusion σ hσ A m ψ hψ u, v⟫_ℂ).re =
    (⟪Q (T f), T (affineSchwartzDiffusion A g)⟫_ℂ -
      ⟪Q (T (affineSchwartzDiffusion A f)), T g⟫_ℂ).re
  rw [hsum f, hsum g, map_sum, inner_sum, sum_inner, ← Finset.sum_sub_distrib]
  simp only [affineExpandingBesselDiffusion, ContinuousLinearMap.sum_apply, sum_inner, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ =>
    diffusionCommutatorDirection_schwartz hσ A m ψ f g hψ i hu hv

private theorem norm_diffusionCommutatorDirection_le {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (i : Fin 3) :
    ‖diffusionCommutatorDirection σ hσ A m ψ hψ i‖ ≤
      2 * ((3 * (2 * Real.pi)) * ‖A.symm.toContinuousLinearMap‖) *
        (maskDerivativeConstant / antiWickMaskRadius m) := by
  let B := (maskDerivativeOperator A m ψ hψ i).restrictScalars ℝ
  let d := direction A i
  let L := scalarBesselValue 1 zero_le_one
  let J := scalarNegativeSnapshot σ (zero_le_one.trans hσ)
  let N := scalarBesselFlux σ hσ d
  let P := scalarBesselDerivative 1 le_rfl d
  let K := (3 * (2 * Real.pi)) * ‖A.symm.toContinuousLinearMap‖
  let β := maskDerivativeConstant / antiWickMaskRadius m
  have hd : ‖d‖ ≤ ‖A.symm.toContinuousLinearMap‖ := by
    simpa only [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one] using
      A.symm.toContinuousLinearMap.le_opNorm (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have hB : ‖B‖ ≤ β := by
    change ‖(maskDerivativeOperator A m ψ hψ i).restrictScalars ℝ‖ ≤ _
    rw [ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
    exact norm_maskDerivativeOperator_le A m ψ hψ i
  have hL : ‖L‖ ≤ 1 := @norm_physicalFourierSobolevCLM_le_one ℂ _ _ _ complexScalarTower 1 zero_le_one
  have hJ : ‖J‖ ≤ 1 :=
    @norm_negativeBesselSnapshotCLM_le_one ℂ _ _ _ complexScalarTower σ (zero_le_one.trans hσ)
  have hN : ‖N‖ ≤ K := (@norm_besselDirectionalFlux_le ℂ _ _ _ complexScalarTower σ hσ d).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have hP : ‖P‖ ≤ K :=
    (@norm_physicalBesselDirectionalDerivative_le ℂ _ _ _ complexScalarTower 1 le_rfl d).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
  change ‖N.comp (B.comp L) + J.comp (B.comp P)‖ ≤ 2 * K * β
  have h₁ : ‖N.comp (B.comp L)‖ ≤ K * β := calc
    _ ≤ ‖N‖ * ‖B.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * (β * 1) := by
      have h : ‖B.comp L‖ ≤ β * 1 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hB hL (norm_nonneg _) (maskDerivativeBound_pos m).le)
      exact mul_le_mul hN h (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_one]
  have h₂ : ‖J.comp (B.comp P)‖ ≤ K * β := calc
    _ ≤ ‖J‖ * ‖B.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (β * K) := by
      have h : ‖B.comp P‖ ≤ β * K :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hB hP (norm_nonneg _) (maskDerivativeBound_pos m).le)
      exact mul_le_mul hJ h (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul, mul_comm]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The negative Sobolev operator norm decays with the inverse mask
    radius, uniformly for frames with a common inverse norm bound. -/
theorem exists_norm_affineExpandingBesselDiffusion_le :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ) (hσ : 1 ≤ σ) (A : V ≃L[ℝ] V) (m : ℕ)
      (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1),
      ‖affineExpandingBesselDiffusion σ hσ A m ψ hψ‖ ≤
        C / antiWickMaskRadius m * ‖A.symm.toContinuousLinearMap‖ := by
  refine ⟨6 * (3 * (2 * Real.pi)) * maskDerivativeConstant, by
    have := maskDerivativeConstant_pos
    positivity, fun σ hσ A m ψ hψ => ?_⟩
  unfold affineExpandingBesselDiffusion
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    norm_diffusionCommutatorDirection_le hσ A m ψ hψ i).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The commutator tends to zero in operator norm uniformly over any
    family of frames with bounded inverses. -/
theorem eventually_norm_affineExpandingBesselDiffusion_lt {M ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ (σ : ℝ) (hσ : 1 ≤ σ) (A : V ≃L[ℝ] V),
      ‖A.symm.toContinuousLinearMap‖ ≤ M →
      ∀ (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1),
        ‖affineExpandingBesselDiffusion σ hσ A m ψ hψ‖ < ε := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_affineExpandingBesselDiffusion_le
  have hlim : Tendsto (fun m => C * (antiWickMaskRadius m)⁻¹ * M) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_inv_antiWickMaskRadius.const_mul C).mul_const M
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with m hm σ hσ A hA ψ hψ
  calc
    _ ≤ C / antiWickMaskRadius m * ‖A.symm.toContinuousLinearMap‖ := hbound σ hσ A m ψ hψ
    _ ≤ C / antiWickMaskRadius m * M :=
      mul_le_mul_of_nonneg_left hA (div_nonneg hC.le (pow_nonneg (by norm_num) _))
    _ < ε := by simpa only [div_eq_mul_inv] using hm

/-- The window transported by the determinant-one affine frame. -/
noncomputable def affineAntiWickWindow (A : V ≃L[ℝ] V) (ψ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ

theorem affineAntiWickWindow_normalized (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) :
    ∫⁻ x : V, ‖affineAntiWickWindow A ψ x‖ₑ ^ (2 : ℕ) = 1 :=
  (lintegral_sq_schwartz_pullback ψ A (affine_measurePreserving_of_det_one A hdet)).trans hψ

private noncomputable def signalPullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) : S →ₗᵢ[ℂ] S :=
  Lp.compMeasurePreservingₗᵢ ℂ A (affine_measurePreserving_of_det_one A hdet)

private theorem signalPullback_symm_apply (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (u : S) :
    signalPullback A hdet (signalPullback A.symm (affine_frame_det_symm_eq_one A hdet) u) = u := by
  let hA := affine_measurePreserving_of_det_one A hdet
  let hI := affine_measurePreserving_of_det_one A.symm (affine_frame_det_symm_eq_one A hdet)
  let v := signalPullback A.symm (affine_frame_det_symm_eq_one A hdet) u
  have hv := (Lp.coeFn_compMeasurePreserving u hI).comp_tendsto hA.quasiMeasurePreserving.tendsto_ae
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v hA, hv] with x hx hx'
  change v (A x) = u (A.symm (A x)) at hx'
  change Lp.compMeasurePreserving A hA v x = u x
  rw [hx]
  change v (A x) = u x
  rw [hx', A.symm_apply_apply]

private theorem continuous_signalPullback {X : Type*} [TopologicalSpace X] {A : X → V ≃L[ℝ] V}
    (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun x => (A x).toContinuousLinearMap)) {z : X → S} (hz : Continuous z) :
    Continuous (fun x => signalPullback (A x) (hdet x) (z x)) := by
  let f (x : X) : C(V, V) := ⟨A x, (A x).continuous⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hA.comp continuous_fst).clm_apply continuous_snd
  exact hz.compMeasurePreservingLp hf
    (fun x => affine_measurePreserving_of_det_one (A x) (hdet x)) ENNReal.ofNat_ne_top

private theorem boundedShortTimeAntiWick_apply_eq_smul (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (b : V × V → ℝ) (hb : Measurable b)
    {B : ℝ} (hB : 0 < B) (hbB : ∀ z, |b z| ≤ B) (u : S) :
    boundedShortTimeAntiWick ψ hψ b hb hB hbB u =
      (B : ℂ) • shortTimeAntiWick ψ hψ (fun z => b z / B) (hb.div_const B)
        (fun z => by rw [abs_div, abs_of_pos hB]; exact (div_le_one₀ hB).mpr (hbB z)) u := by
  simp only [boundedShortTimeAntiWick, boundedRealL2Multiplier, shortTimeAntiWick, antiWick,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul]

private theorem maskDerivative_transport (A : V ≃L[ℝ] V) (m : ℕ) (i : Fin 3) (z : V × V) :
    affineExpandingAntiWickPositionDerivative A m (direction A i) z =
      affineExpandingAntiWickPositionDerivative (ContinuousLinearEquiv.refl ℝ V) m
        (direction (ContinuousLinearEquiv.refl ℝ V) i)
        (Prod.map A A.symm.toContinuousLinearMap.adjoint z) := by
  simp [affineExpandingAntiWickPositionDerivative, direction]

private theorem maskDerivativeOperator_pullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (i : Fin 3) (u : S) :
    maskDerivativeOperator A m (affineAntiWickWindow A ψ)
      (affineAntiWickWindow_normalized A hdet ψ hψ) i u =
      signalPullback A hdet (maskDerivativeOperator (ContinuousLinearEquiv.refl ℝ V) m ψ hψ i
        (signalPullback A.symm (affine_frame_det_symm_eq_one A hdet) u)) := by
  let I := ContinuousLinearEquiv.refl ℝ V
  let b := affineExpandingAntiWickPositionDerivative I m (direction I i)
  let B := maskDerivativeConstant / antiWickMaskRadius m
  let κ := Prod.map A A.symm.toContinuousLinearMap.adjoint
  let U := signalPullback A hdet
  let Uinv := signalPullback A.symm (affine_frame_det_symm_eq_one A hdet)
  have hb := measurable_affineExpandingAntiWickPositionDerivative I m (direction I i)
  have hB := maskDerivativeBound_pos m
  have hdiv (p : V × V) : |b p / B| ≤ 1 := by
    rw [abs_div, abs_of_pos hB]
    exact (div_le_one₀ hB).mpr (abs_maskDerivative_le I m i p)
  have hκ : affineExpandingAntiWickPositionDerivative A m (direction A i) = b ∘ κ :=
    funext (maskDerivative_transport A m i)
  apply ext_inner_right ℂ
  intro v
  have hu : U (Uinv u) = u := signalPullback_symm_apply A hdet u
  have hv : U (Uinv v) = v := signalPullback_symm_apply A hdet v
  let W := affineAntiWickWindow A ψ
  let hW := affineAntiWickWindow_normalized A hdet ψ hψ
  let Q := maskDerivativeOperator I m ψ hψ i
  let QA := maskDerivativeOperator A m W hW i
  let hκm := ((affine_measurePreserving_of_det_one A hdet).prod
    (affine_inverse_adjoint_measurePreserving_of_det_one A hdet)).measurable
  have hcongr {p r : V × V → ℝ} (he : p = r) (hp : Measurable p) (hr : Measurable r)
      (hpB : ∀ z, |p z| ≤ B) (hrB : ∀ z, |r z| ≤ B) :
      boundedShortTimeAntiWick W hW p hp hB hpB = boundedShortTimeAntiWick W hW r hr hB hrB := by
    subst r
    rfl
  have hQA : QA = boundedShortTimeAntiWick W hW (b ∘ κ) (hb.comp hκm) hB
      (fun z => abs_maskDerivative_le I m i (κ z)) :=
    hcongr hκ _ _ _ _
  have hpair : ⟪QA (U (Uinv u)), U (Uinv v)⟫_ℂ = ⟪Q (Uinv u), Uinv v⟫_ℂ := by
    have h := shortTimeAntiWick_pullback_inner ψ hψ A (affine_measurePreserving_of_det_one A hdet)
      (affine_inverse_adjoint_measurePreserving_of_det_one A hdet) (hb.div_const B) hdiv (Uinv u) (Uinv v)
    rw [hQA]
    simp only [Q, maskDerivativeOperator, boundedShortTimeAntiWick_apply_eq_smul, inner_smul_left]
    exact congrArg (fun z : ℂ => (starRingEnd ℂ) (B : ℂ) * z) h
  calc
    ⟪QA u, v⟫_ℂ = ⟪QA (U (Uinv u)), U (Uinv v)⟫_ℂ := by rw [hu, hv]
    _ = ⟪Q (Uinv u), Uinv v⟫_ℂ := hpair
    _ = ⟪U (Q (Uinv u)), U (Uinv v)⟫_ℂ := (U.inner_map_map _ _).symm
    _ = _ := by rw [hv]

private theorem continuous_maskDerivativeOperator {X : Type*} [TopologicalSpace X]
    {A : X → V ≃L[ℝ] V} (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun x => (A x).toContinuousLinearMap))
    (hI : Continuous (fun x => (A x).symm.toContinuousLinearMap))
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1)
    (i : Fin 3) {z : X → S} (hz : Continuous z) :
    Continuous (fun x => maskDerivativeOperator (A x) m (affineAntiWickWindow (A x) ψ)
      (affineAntiWickWindow_normalized (A x) (hdet x) ψ hψ) i (z x)) := by
  have he : (fun x => maskDerivativeOperator (A x) m (affineAntiWickWindow (A x) ψ)
      (affineAntiWickWindow_normalized (A x) (hdet x) ψ hψ) i (z x)) =
    fun x => signalPullback (A x) (hdet x)
      (maskDerivativeOperator (ContinuousLinearEquiv.refl ℝ V) m ψ hψ i
        (signalPullback (A x).symm (affine_frame_det_symm_eq_one (A x) (hdet x)) (z x))) :=
    funext fun x => maskDerivativeOperator_pullback (A x) (hdet x) m ψ hψ i (z x)
  rw [he]
  exact continuous_signalPullback hdet hA
    ((maskDerivativeOperator (ContinuousLinearEquiv.refl ℝ V) m ψ hψ i).continuous.comp
      (continuous_signalPullback (fun x => affine_frame_det_symm_eq_one (A x) (hdet x)) hI hz))

/-- Strong continuity of the commutator with the transported window,
    as the frame and the positive Sobolev coordinate vary. -/
theorem continuous_affineExpandingBesselDiffusion {X : Type*} [TopologicalSpace X]
    {σ : ℝ} (hσ : 1 ≤ σ) {A : X → V ≃L[ℝ] V}
    (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun x => (A x).toContinuousLinearMap))
    (hI : Continuous (fun x => (A x).symm.toContinuousLinearMap))
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) {z : X → S}
    (hz : Continuous z) :
    Continuous (fun x => affineExpandingBesselDiffusion σ hσ (A x) m (affineAntiWickWindow (A x) ψ)
      (affineAntiWickWindow_normalized (A x) (hdet x) ψ hψ) (z x)) := by
  simp only [affineExpandingBesselDiffusion, ContinuousLinearMap.sum_apply]
  apply continuous_finset_sum
  intro i _
  have hd : Continuous (fun x => direction (A x) i) := hI.clm_apply continuous_const
  have hfirst := @continuous_besselDirectionalFlux_apply ℂ _ _ _ complexScalarTower X _ σ hσ _ _
    hd (continuous_maskDerivativeOperator hdet hA hI m ψ hψ i
      ((scalarBesselValue 1 zero_le_one).continuous.comp hz))
  have hp := @continuous_physicalBesselDirectionalDerivative_apply ℂ _ _ _ complexScalarTower
    X _ 1 le_rfl _ _ hd hz
  have hsecond := (scalarNegativeSnapshot σ (zero_le_one.trans hσ)).continuous.comp
    (continuous_maskDerivativeOperator hdet hA hI m ψ hψ i hp)
  exact hfirst.add hsecond

end NavierStokes
