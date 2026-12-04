import AffineMetricEnergy
import LacunaryEnergyLimit

/-!
# Affine metric dissipation on root cylinders

The coordinate gradient is stored with its Euclidean tensor norm. Applying
the inverse frame to the derivative direction and its transpose to the
one-form component gives the dissipation from `AffineMetricEnergy`.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

abbrev SpatialGradientTensor := EuclideanSpace ℝ (Fin 3 × Fin 3)

local notation "EndSpace" => (Space →L[ℝ] Space)
local notation "Tensor" => SpatialGradientTensor

/-- The first coordinate indexes the direction of differentiation. -/
noncomputable def spatialGradientTensor : EndSpace →L[ℝ] Tensor :=
  (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k =>
      (ContinuousLinearMap.proj k.2).comp (ContinuousLinearMap.apply ℝ Space (basis k.1)))

theorem spatialGradientTensor_apply (D : EndSpace) (i j : Fin 3) :
    (spatialGradientTensor D).ofLp (i, j) = D (basis i) j := rfl

private noncomputable def spatialGradientMap : Tensor →L[ℝ] EndSpace :=
  ∑ k : Fin 3 × Fin 3,
    ((ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).toContinuousLinearMap).smulRight
      ((ContinuousLinearMap.proj k.1 : Space →L[ℝ] ℝ).smulRight (basis k.2))

private theorem spatialGradientMap_apply (g : Tensor) (x : Space) (j : Fin 3) :
    spatialGradientMap g x j = ∑ i : Fin 3, x i * g.ofLp (i, j) := by
  simp only [spatialGradientMap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ k : Fin 3, g.ofLp (i, k) * (x i * basis k j)) = _
  simp [basis, Pi.single_apply, mul_comm]

private theorem spatialGradientMap_tensor (D : EndSpace) :
    spatialGradientMap (spatialGradientTensor D) = D := by
  ext x j
  have hx : (∑ i : Fin 3, x i • basis i) = x := by
    ext k
    simp [basis, Pi.single_apply, Finset.sum_apply]
  rw [spatialGradientMap_apply]
  conv_rhs => rw [← hx, map_sum]
  simp [spatialGradientTensor_apply, map_smul, Finset.sum_apply]

private theorem spatialGradientTensor_map (g : Tensor) :
    spatialGradientTensor (spatialGradientMap g) = g := by
  apply (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).injective
  funext k
  obtain ⟨i, j⟩ := k
  change (spatialGradientTensor (spatialGradientMap g)).ofLp (i, j) = g.ofLp (i, j)
  rw [spatialGradientTensor_apply, spatialGradientMap_apply]
  simp [basis, Pi.single_apply]

/-- Matrix coefficients with the Euclidean tensor norm represent the same
    real spatial operator in the weak frame derivative. -/
noncomputable def spatialGradientTensorEquiv : EndSpace ≃L[ℝ] Tensor where
  toLinearEquiv :=
    { toFun := spatialGradientTensor
      invFun := spatialGradientMap
      left_inv := spatialGradientMap_tensor
      right_inv := spatialGradientTensor_map
      map_add' := spatialGradientTensor.map_add
      map_smul' := spatialGradientTensor.map_smul }
  continuous_toFun := spatialGradientTensor.continuous
  continuous_invFun := spatialGradientMap.continuous

theorem spatialGradientTensorEquiv_toContinuousLinearMap :
    spatialGradientTensorEquiv.toContinuousLinearMap = spatialGradientTensor := rfl

/-- For the inverse frame `G`, this sends `D` to `Gᵀ D G`. -/
noncomputable def affineGradientTensorOperator (G : EndSpace) : Tensor →L[ℝ] Tensor :=
  spatialGradientTensor.comp
    (((ContinuousLinearMap.compL ℝ Space Space Space (spatialTranspose G)).comp
      ((ContinuousLinearMap.compL ℝ Space Space Space).flip G)).comp spatialGradientMap)

private theorem affineGradientTensorOperator_apply (G : EndSpace) (g : Tensor) :
    affineGradientTensorOperator G g =
      spatialGradientTensor ((spatialTranspose G).comp ((spatialGradientMap g).comp G)) := rfl

theorem continuous_affineGradientTensorOperator : Continuous affineGradientTensorOperator := by
  let C := ContinuousLinearMap.compL ℝ Space Space Space
  change Continuous (fun G : EndSpace => spatialGradientTensor.comp
    (((C (spatialTranspose G)).comp (C.flip G)).comp spatialGradientMap))
  exact continuous_const.clm_comp
    (((C.continuous.comp spatialTranspose.continuous).clm_comp C.flip.continuous).clm_comp continuous_const)

/-- This squared norm is the manuscript's metric dissipation density for the
    spatial derivative in the one-form coordinates. -/
theorem affineOneFormDissipation_eq_norm_affineGradientTensor (e : Space ≃L[ℝ] Space)
    (W : Velocity) (z : Spacetime) : affineOneFormDissipation e W z =
      ‖affineGradientTensorOperator e.symm.toContinuousLinearMap
        (spatialGradientTensor (spatialFDeriv W z))‖ ^ 2 := by
  rw [affineGradientTensorOperator_apply, spatialGradientMap_tensor, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp [affineOneFormDissipation, squaredSpeed, spatialGradientTensor_apply, sq_abs, Real.norm_eq_abs]

set_option maxRecDepth 2500 in
theorem affineGradientTensorOperator_inverse (e : Space ≃L[ℝ] Space) (g : Tensor) :
    affineGradientTensorOperator e.toContinuousLinearMap
        (affineGradientTensorOperator e.symm.toContinuousLinearMap g) = g := by
  rw [affineGradientTensorOperator_apply, affineGradientTensorOperator_apply, spatialGradientMap_tensor]
  have h : (spatialTranspose e.toContinuousLinearMap).comp
      (((spatialTranspose e.symm.toContinuousLinearMap).comp
        ((spatialGradientMap g).comp e.symm.toContinuousLinearMap)).comp e.toContinuousLinearMap) =
      spatialGradientMap g := by
    apply ContinuousLinearMap.ext
    intro x
    exact (congrArg (fun q => spatialTranspose e.toContinuousLinearMap
      (spatialTranspose e.symm.toContinuousLinearMap (spatialGradientMap g q)))
      (e.symm_apply_apply x)).trans (spatialTranspose_symm_apply e.symm (spatialGradientMap g x))
  rw [h, spatialGradientTensor_map]

/-- A uniform bound on the frame gives a uniform coercivity constant for
    the inverse-frame dissipation. -/
theorem exists_affineGradientTensor_coercivity (R : ℝ) : ∃ α > 0,
    ∀ (e : Space ≃L[ℝ] Space) (g : Tensor), ‖e.toContinuousLinearMap‖ ≤ R →
      α * ‖g‖ ^ 2 ≤ ‖affineGradientTensorOperator e.symm.toContinuousLinearMap g‖ ^ 2 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EndSpace) R).exists_bound_of_continuousOn
    continuous_affineGradientTensorOperator.continuousOn
  let C : ℝ := max 1 M
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(C ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hC), fun e g he => ?_⟩
  have hbound : ‖affineGradientTensorOperator e.toContinuousLinearMap‖ ≤ C :=
    (hM _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using he)).trans (le_max_right _ _)
  have hnorm : ‖g‖ ≤ C * ‖affineGradientTensorOperator e.symm.toContinuousLinearMap g‖ := calc
    ‖g‖ = ‖affineGradientTensorOperator e.toContinuousLinearMap
        (affineGradientTensorOperator e.symm.toContinuousLinearMap g)‖ := by
          rw [affineGradientTensorOperator_inverse]
    _ ≤ _ := ((affineGradientTensorOperator e.toContinuousLinearMap).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  rw [← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hC), mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

section PointwiseOperators

variable {X H K : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]

private theorem norm_pointwise_apply_le {A : X → H →L[ℝ] K} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (u : Lp H 2 μ) :
    ∀ᵐ x ∂μ, ‖A x (u x)‖ ≤ ‖(C • (u : X → H)) x‖ := by
  filter_upwards [hbound] with x hx
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
  exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private theorem memLp_pointwise_apply {A : X → H →L[ℝ] K} (hm : AEStronglyMeasurable A μ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (u : Lp H 2 μ) :
    MemLp (fun x => A x (u x)) 2 μ :=
  ((Lp.memLp u).const_smul C).of_le
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hm.prodMk (Lp.aestronglyMeasurable u))) (norm_pointwise_apply_le hC hbound u)

/-- Apply a bounded space-time family of linear operators to the values of an
    `L²` field. -/
noncomputable def pointwiseL2Operator (A : X → H →L[ℝ] K) (hm : AEStronglyMeasurable A μ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) : Lp H 2 μ →L[ℝ] Lp K 2 μ := by
  let m := memLp_pointwise_apply hm hC hbound
  let p (u : Lp H 2 μ) := (m u).toLp (fun x => A x (u x))
  let L : Lp H 2 μ →ₗ[ℝ] Lp K 2 μ :=
    { toFun := p
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(m (u + v)).coeFn_toLp, (m u).coeFn_toLp, (m v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add (p u) (p v)] with x huv hu hv hab hcd
        change p (u + v) x = (p u + p v) x
        rw [huv, hcd]
        change A x ((u + v) x) = p u x + p v x
        rw [hu, hv]
        change (u + v) x = u x + v x at hab
        rw [hab, map_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [(m (c • u)).coeFn_toLp, (m u).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (p u)] with x hcu hu hab hcd
        change p (c • u) x = (c • p u) x
        rw [hcu, hcd]
        change A x ((c • u) x) = c • p u x
        change (c • u) x = c • u x at hab
        rw [hu, hab, map_smul] }
  refine L.mkContinuous C fun u => ?_
  change ‖p u‖ ≤ C * ‖u‖
  rw [Lp.norm_toLp, Lp.norm_def]
  have h := eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) (norm_pointwise_apply_le hC hbound u)
  rw [eLpNorm_const_smul] at h
  have hfinite := (Lp.memLp u).eLpNorm_lt_top.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hfinite) h
  simpa only [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hC] using hr

theorem coeFn_pointwiseL2Operator {A : X → H →L[ℝ] K} (hm : AEStronglyMeasurable A μ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (u : Lp H 2 μ) :
    (fun x => pointwiseL2Operator A hm hC hbound u x) =ᵐ[μ] (fun x => A x (u x)) :=
  (memLp_pointwise_apply hm hC hbound u).coeFn_toLp

theorem norm_pointwiseL2Operator_le {A : X → H →L[ℝ] K} (hm : AEStronglyMeasurable A μ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) :
    ‖pointwiseL2Operator A hm hC hbound‖ ≤ C := by
  unfold pointwiseL2Operator
  exact LinearMap.mkContinuous_norm_le _ hC _

theorem norm_pointwiseL2Operator_sub_le {A B : X → H →L[ℝ] K}
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ) {C D ε : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hbA : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (hbB : ∀ᵐ x ∂μ, ‖B x‖ ≤ D) (hdiff : ∀ᵐ x ∂μ, ‖A x - B x‖ ≤ ε) :
    ‖pointwiseL2Operator A hA hC hbA - pointwiseL2Operator B hB hD hbB‖ ≤ ε := by
  have heq : pointwiseL2Operator A hA hC hbA - pointwiseL2Operator B hB hD hbB =
      pointwiseL2Operator (A - B) (hA.sub hB) hε hdiff := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [coeFn_pointwiseL2Operator hA hC hbA u, coeFn_pointwiseL2Operator hB hD hbB u,
      coeFn_pointwiseL2Operator (hA.sub hB) hε hdiff u,
      Lp.coeFn_sub (pointwiseL2Operator A hA hC hbA u) (pointwiseL2Operator B hB hD hbB u)]
      with x ha hb ht hs
    change ((pointwiseL2Operator A hA hC hbA u) - (pointwiseL2Operator B hB hD hbB u)) x = _
    rw [hs, ht]
    change pointwiseL2Operator A hA hC hbA u x - pointwiseL2Operator B hB hD hbB u x =
      (A x - B x) (u x)
    rw [ha, hb, ContinuousLinearMap.sub_apply]
  rw [heq]
  exact norm_pointwiseL2Operator_le (hA.sub hB) hε hdiff

end PointwiseOperators

local notation "Vector" => EuclideanSpace ℝ (Fin 3)
local notation "vectorCoordinates" => EuclideanSpace.equiv (Fin 3) ℝ

private noncomputable def affineOneFormVectorOperator (G : EndSpace) : Vector →L[ℝ] Vector :=
  (vectorCoordinates).symm.toContinuousLinearMap.comp
    ((spatialTranspose G).comp (vectorCoordinates).toContinuousLinearMap)

private theorem continuous_affineOneFormVectorOperator : Continuous affineOneFormVectorOperator := by
  unfold affineOneFormVectorOperator
  exact continuous_const.clm_comp (spatialTranspose.continuous.clm_comp continuous_const)

private theorem affineOneFormEnergy_eq_half_norm_vectorOperator (e : Space ≃L[ℝ] Space) (u : Vector) :
    affineOneFormEnergy e (vectorCoordinates u) =
      (1 / 2 : ℝ) * ‖affineOneFormVectorOperator e.symm.toContinuousLinearMap u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [affineOneFormEnergy, squaredSpeed, Real.norm_eq_abs, sq_abs]
  rfl

private theorem affineOneFormVectorOperator_inverse_apply (e : Space ≃L[ℝ] Space) (u : Vector) :
    affineOneFormVectorOperator e.toContinuousLinearMap
      (affineOneFormVectorOperator e.symm.toContinuousLinearMap u) = u := by
  apply (vectorCoordinates).injective
  simp only [affineOneFormVectorOperator, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact spatialTranspose_symm_apply e.symm (vectorCoordinates u)

set_option maxHeartbeats 500000 in
/-- Uniform bounds on the frame and inverse frame make the metric energy
    uniformly equivalent to the Euclidean kinetic energy density. -/
theorem exists_affineOneFormEnergy_bounds (M : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (e : Space ≃L[ℝ] Space) (u : Vector),
      ‖e.toContinuousLinearMap‖ ≤ M → ‖e.symm.toContinuousLinearMap‖ ≤ M →
      c * ‖u‖ ^ 2 ≤ affineOneFormEnergy e (vectorCoordinates u) ∧
        affineOneFormEnergy e (vectorCoordinates u) ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EndSpace) M).exists_bound_of_continuousOn
    continuous_affineOneFormVectorOperator.continuousOn
  let L := max 1 B
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (A : EndSpace) (hA : ‖A‖ ≤ M) : ‖affineOneFormVectorOperator A‖ ≤ L :=
    (hB A (by simpa only [Metric.mem_closedBall, dist_zero_right] using hA)).trans (le_max_right _ _)
  refine ⟨(1 / 2) / L ^ 2, (1 / 2) * L ^ 2, by positivity, by positivity, ?_⟩
  intro e u he hi
  let z := affineOneFormVectorOperator e.symm.toContinuousLinearMap u
  have hle : ‖z‖ ≤ L * ‖u‖ :=
    ((affineOneFormVectorOperator e.symm.toContinuousLinearMap).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hbound _ hi) (norm_nonneg _))
  have hge : ‖u‖ ≤ L * ‖z‖ := calc
    ‖u‖ = ‖affineOneFormVectorOperator e.toContinuousLinearMap z‖ :=
      congrArg norm (affineOneFormVectorOperator_inverse_apply e u).symm
    _ ≤ L * ‖z‖ := ((affineOneFormVectorOperator e.toContinuousLinearMap).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hbound _ he) (norm_nonneg _))
  rw [affineOneFormEnergy_eq_half_norm_vectorOperator]
  change (1 / 2) / L ^ 2 * ‖u‖ ^ 2 ≤ (1 / 2) * ‖z‖ ^ 2 ∧
    (1 / 2) * ‖z‖ ^ 2 ≤ (1 / 2) * L ^ 2 * ‖u‖ ^ 2
  constructor
  · have hsq : ‖u‖ ^ 2 / L ^ 2 ≤ ‖z‖ ^ 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
      simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ (norm_nonneg u) hge 2
    calc
      (1 / 2) / L ^ 2 * ‖u‖ ^ 2 = (1 / 2) * (‖u‖ ^ 2 / L ^ 2) := by ring
      _ ≤ (1 / 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
  · have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hle 2)
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
    simpa only [mul_pow, mul_assoc] using hsq

private noncomputable def affineOneFormSnapshotOperator {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : EndSpace) : Lp Vector 2 μ →L[ℝ] Lp Vector 2 μ :=
  pointwiseL2Operator (fun _ => affineOneFormVectorOperator G) aestronglyMeasurable_const
    (norm_nonneg _) (Eventually.of_forall fun _ => le_rfl)

private theorem integral_affineOneFormEnergy_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (e : Space ≃L[ℝ] Space) (u : Lp Vector 2 μ) :
    (∫ x, affineOneFormEnergy e (vectorCoordinates (u x)) ∂μ) =
      (1 / 2 : ℝ) * ‖affineOneFormSnapshotOperator μ e.symm.toContinuousLinearMap u‖ ^ 2 := by
  rw [← integral_sq_norm_lp_eq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [coeFn_pointwiseL2Operator
    (A := fun _ => affineOneFormVectorOperator e.symm.toContinuousLinearMap) aestronglyMeasurable_const
    (norm_nonneg (affineOneFormVectorOperator e.symm.toContinuousLinearMap))
    (Eventually.of_forall fun _ => le_rfl) u] with x hx
  change _ = (1 / 2 : ℝ) * ‖affineOneFormSnapshotOperator μ e.symm.toContinuousLinearMap u x‖ ^ 2
  rw [affineOneFormSnapshotOperator]
  change _ = (1 / 2 : ℝ) * ‖pointwiseL2Operator _ _ _ _ u x‖ ^ 2
  rw [hx, affineOneFormEnergy_eq_half_norm_vectorOperator]

/-- Strong convergence of endpoint snapshots and convergence of the inverse
    frame give convergence of their integrated metric energies. -/
theorem tendsto_integral_affineOneFormEnergy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : ℕ → Space ≃L[ℝ] Space} {f : Space ≃L[ℝ] Space} {u : ℕ → Lp Vector 2 μ} {w : Lp Vector 2 μ}
    (he : Tendsto (fun n => (e n).symm.toContinuousLinearMap) atTop (𝓝 f.symm.toContinuousLinearMap))
    (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun n => ∫ x, affineOneFormEnergy (e n) (vectorCoordinates (u n x)) ∂μ) atTop
      (𝓝 (∫ x, affineOneFormEnergy f (vectorCoordinates (w x)) ∂μ)) := by
  let a (n : ℕ) := affineOneFormVectorOperator (e n).symm.toContinuousLinearMap
  let b := affineOneFormVectorOperator f.symm.toContinuousLinearMap
  have hP : Tendsto a atTop (𝓝 b) := (continuous_affineOneFormVectorOperator.tendsto _).comp he
  let A (n : ℕ) := affineOneFormSnapshotOperator μ (e n).symm.toContinuousLinearMap
  let B := affineOneFormSnapshotOperator μ f.symm.toContinuousLinearMap
  have hA : Tendsto A atTop (𝓝 B) := by
    rw [Metric.tendsto_nhds] at hP ⊢
    intro ε hε
    filter_upwards [hP ε hε] with n hn
    rw [dist_eq_norm] at hn ⊢
    exact (norm_pointwiseL2Operator_sub_le (μ := μ)
      (A := fun _ => a n) (B := fun _ => b) aestronglyMeasurable_const aestronglyMeasurable_const
      (norm_nonneg (a n)) (norm_nonneg b) (norm_nonneg (a n - b))
      (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => le_rfl)).trans_lt hn
  have hApply : Continuous (fun p : (Lp Vector 2 μ →L[ℝ] Lp Vector 2 μ) × Lp Vector 2 μ => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hval : Tendsto (fun n => A n (u n)) atTop (𝓝 (B w)) := (hApply.tendsto _).comp (hA.prodMk_nhds hu)
  simpa only [integral_affineOneFormEnergy_eq] using (hval.norm.pow 2).const_mul (1 / 2 : ℝ)

theorem norm_inverse_frame_sub_le (e f : Space ≃L[ℝ] Space) :
    ‖e.symm.toContinuousLinearMap - f.symm.toContinuousLinearMap‖ ≤
      ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap - f.toContinuousLinearMap‖ *
        ‖f.symm.toContinuousLinearMap‖ := by
  let E := e.toContinuousLinearMap
  let F := f.toContinuousLinearMap
  let Ei := e.symm.toContinuousLinearMap
  let Fi := f.symm.toContinuousLinearMap
  change ‖Ei - Fi‖ ≤ ‖Ei‖ * ‖E - F‖ * ‖Fi‖
  have h : Ei - Fi = (Ei.comp (F - E)).comp Fi := by
    apply ContinuousLinearMap.ext
    intro x
    change e.symm x - f.symm x = e.symm (f (f.symm x) - e (f.symm x))
    rw [f.apply_symm_apply, map_sub, e.symm_apply_apply]
  rw [h, norm_sub_rev E F]
  exact ((Ei.comp (F - E)).opNorm_comp_le Fi).trans
    (mul_le_mul_of_nonneg_right (Ei.opNorm_comp_le (F - E)) (norm_nonneg _))

/-- Uniform convergence of the root frames controls their inverses whenever
    the inverse norms share a bound. -/
theorem ae_uniform_inverse_frame_convergence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : ℕ → X → Space ≃L[ℝ] Space} {f : X → Space ≃L[ℝ] Space} {R : ℝ} (hR : 0 ≤ R)
    (he : ∀ n, ∀ᵐ x ∂μ, ‖(e n x).symm.toContinuousLinearMap‖ ≤ R)
    (hf : ∀ᵐ x ∂μ, ‖(f x).symm.toContinuousLinearMap‖ ≤ R)
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖(e n x).toContinuousLinearMap - (f x).toContinuousLinearMap‖ < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖(e n x).symm.toContinuousLinearMap - (f x).symm.toContinuousLinearMap‖ < ε := by
  intro ε hε
  let δ := ε / (R ^ 2 + 1)
  have hden : 0 < R ^ 2 + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hbudget : δ * (R ^ 2 + 1) = ε := div_mul_cancel₀ _ hden.ne'
  filter_upwards [hlim δ hδ] with n hn
  filter_upwards [he n, hf, hn] with x hne hnf hx
  calc
    _ ≤ ‖(e n x).symm.toContinuousLinearMap‖ *
        ‖(e n x).toContinuousLinearMap - (f x).toContinuousLinearMap‖ *
        ‖(f x).symm.toContinuousLinearMap‖ := norm_inverse_frame_sub_le _ _
    _ ≤ R * δ * R := by gcongr
    _ < ε := by
      have hsum : R * δ * R + δ = ε := calc
        _ = δ * (R ^ 2 + 1) := by ring
        _ = ε := hbudget
      linarith

/-- Bounded inverse-frame coefficients that converge uniformly up to null
    sets give metric gradient operators converging in `L²` operator norm. -/
theorem exists_L2_affineGradientOperator_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℕ → X → EndSpace} {Glim : X → EndSpace} {R : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (G n) μ) (hmlim : AEStronglyMeasurable Glim μ)
    (hG : ∀ n, ∀ᵐ x ∂μ, ‖G n x‖ ≤ R) (hGlim : ∀ᵐ x ∂μ, ‖Glim x‖ ≤ R)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖G n x - Glim x‖ < ε) :
    ∃ (A : ℕ → Lp Tensor 2 μ →L[ℝ] Lp Tensor 2 μ) (B : Lp Tensor 2 μ →L[ℝ] Lp Tensor 2 μ),
      Tendsto A atTop (𝓝 B) ∧
      (∀ n u, (fun x => A n u x) =ᵐ[μ] fun x => affineGradientTensorOperator (G n x) (u x)) ∧
      ∀ u, (fun x => B u x) =ᵐ[μ] fun x => affineGradientTensorOperator (Glim x) (u x) := by
  let S := Metric.closedBall (0 : EndSpace) R
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn continuous_affineGradientTensorOperator.continuousOn
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hmem {D : EndSpace} (hD : ‖D‖ ≤ R) : D ∈ S := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hD
  let a (n : ℕ) (x : X) := affineGradientTensorOperator (G n x)
  let b (x : X) := affineGradientTensorOperator (Glim x)
  have ha (n : ℕ) : AEStronglyMeasurable (a n) μ :=
    continuous_affineGradientTensorOperator.comp_aestronglyMeasurable (hm n)
  have hb : AEStronglyMeasurable b μ := continuous_affineGradientTensorOperator.comp_aestronglyMeasurable hmlim
  have hCa (n : ℕ) : ∀ᵐ x ∂μ, ‖a n x‖ ≤ C :=
    (hG n).mono fun _ hx => (hM _ (hmem hx)).trans (le_max_right _ _)
  have hCb : ∀ᵐ x ∂μ, ‖b x‖ ≤ C :=
    hGlim.mono fun _ hx => (hM _ (hmem hx)).trans (le_max_right _ _)
  let A := fun n => pointwiseL2Operator (a n) (ha n) hC (hCa n)
  let B := pointwiseL2Operator b hb hC hCb
  refine ⟨A, B, Metric.tendsto_nhds.mpr ?_, fun n u => coeFn_pointwiseL2Operator (ha n) hC (hCa n) u,
    fun u => coeFn_pointwiseL2Operator hb hC hCb u⟩
  intro ε hε
  have huc := hS.uniformContinuousOn_of_continuous continuous_affineGradientTensorOperator.continuousOn
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  filter_upwards [hconv δ hδ] with n hn
  have hd : ∀ᵐ x ∂μ, ‖a n x - b x‖ ≤ ε / 2 := by
    filter_upwards [hG n, hGlim, hn] with x hx hy hxy
    change ‖affineGradientTensorOperator (G n x) - affineGradientTensorOperator (Glim x)‖ ≤ ε / 2
    rw [← dist_eq_norm]
    exact (hsmall _ (hmem hx) _ (hmem hy) (by rwa [dist_eq_norm])).le
  rw [dist_eq_norm]
  exact (norm_pointwiseL2Operator_sub_le (ha n) hb hC hC (half_pos hε).le (hCa n) hCb hd).trans_lt
    (half_lt_self hε)

/-- The cylinder energy limit with the one-form metric dissipation. A uniform
    forward frame bound and the approximate energy inequalities provide the
    required bound on the unweighted gradients. -/
theorem affineCylinder_energy_balance_of_weak_gradient {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : ℕ → X → Space ≃L[ℝ] Space} {f : X → Space ≃L[ℝ] Space}
    {v : ℕ → Lp Tensor 2 μ} {w : Lp Tensor 2 μ} {R ν E₀ E₁ : ℝ} {initial terminal error : ℕ → ℝ}
    (hR : 0 ≤ R) (hν : 0 < ν)
    (hme : ∀ n, AEStronglyMeasurable (fun x => (e n x).symm.toContinuousLinearMap) μ)
    (hmf : AEStronglyMeasurable (fun x => (f x).symm.toContinuousLinearMap) μ)
    (hforward : ∀ n, ∀ᵐ x ∂μ, ‖(e n x).toContinuousLinearMap‖ ≤ R)
    (hei : ∀ n, ∀ᵐ x ∂μ, ‖(e n x).symm.toContinuousLinearMap‖ ≤ R)
    (hfi : ∀ᵐ x ∂μ, ‖(f x).symm.toContinuousLinearMap‖ ≤ R)
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖(e n x).toContinuousLinearMap - (f x).toContinuousLinearMap‖ < ε)
    (hweak : ∀ z, Tendsto (fun n => ⟪z, v n⟫_ℝ) atTop (𝓝 ⟪z, w⟫_ℝ))
    (h₀ : Tendsto initial atTop (𝓝 E₀)) (h₁ : Tendsto terminal atTop (𝓝 E₁))
    (herr : Tendsto error atTop (𝓝 0))
    (hbalance : ∀ᶠ n in atTop, terminal n + ν *
      (∫ x, ‖affineGradientTensorOperator (e n x).symm.toContinuousLinearMap (v n x)‖ ^ 2 ∂μ) ≤
        initial n + error n) :
    Integrable (fun x => ‖affineGradientTensorOperator (f x).symm.toContinuousLinearMap (w x)‖ ^ 2) μ ∧
      E₁ + ν * (∫ x, ‖affineGradientTensorOperator (f x).symm.toContinuousLinearMap (w x)‖ ^ 2 ∂μ) ≤ E₀ := by
  obtain ⟨A, B, hAB, hA, hB⟩ := exists_L2_affineGradientOperator_limit hme hmf hei hfi
    (ae_uniform_inverse_frame_convergence hR hei hfi hlim)
  have hbalance' : ∀ᶠ n in atTop, terminal n + ν * ‖A n (v n)‖ ^ 2 ≤ initial n + error n := by
    filter_upwards [hbalance] with n hn
    simpa only [← integral_sq_norm_lp_eq (A n (v n)),
      integral_congr_ae ((hA n (v n)).mono fun x hx => congrArg (fun g : Tensor => ‖g‖ ^ 2) hx)] using hn
  obtain ⟨α, hα, hcoer⟩ := exists_affineGradientTensor_coercivity R
  have hgrad (n : ℕ) : α * ‖v n‖ ^ 2 ≤ ‖A n (v n)‖ ^ 2 := by
    rw [← integral_sq_norm_lp_eq (v n), ← integral_sq_norm_lp_eq (A n (v n)), ← integral_const_mul]
    have hsquare (u : Lp Tensor 2 μ) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    apply integral_mono_ae ((hsquare (v n)).const_mul α) (hsquare (A n (v n)))
    filter_upwards [hforward n, hA n (v n)] with x hx heq
    change α * ‖v n x‖ ^ 2 ≤ ‖A n (v n) x‖ ^ 2
    rw [heq]
    exact hcoer (e n x) (v n x) hx
  have hbudget : Tendsto (fun n => initial n + error n - terminal n) atTop (𝓝 (E₀ - E₁)) := by
    simpa only [add_zero] using (h₀.add herr).sub h₁
  let C := max 0 ((E₀ - E₁ + 1) / (ν * α))
  have hC : 0 ≤ C := le_max_left _ _
  have hbound : ∀ᶠ n in atTop, ‖v n‖ ≤ Real.sqrt C := by
    filter_upwards [hbalance', (tendsto_order.mp hbudget).2 (E₀ - E₁ + 1) (by linarith)] with n hn hb
    have hd := (mul_le_mul_of_nonneg_left (hgrad n) hν.le).trans
      (show ν * ‖A n (v n)‖ ^ 2 ≤ initial n + error n - terminal n by linarith)
    have hd' : ‖v n‖ ^ 2 * (ν * α) ≤ E₀ - E₁ + 1 := calc
      _ = ν * (α * ‖v n‖ ^ 2) := by ring
      _ ≤ _ := hd.trans hb.le
    have hs : ‖v n‖ ^ 2 ≤ C := ((le_div_iff₀ (mul_pos hν hα)).mpr hd').trans (le_max_right _ _)
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa only [Real.sq_sqrt hC] using hs)
  exact cylinder_energy_balance_of_weak_metric_gradient hν.le hweak hbound hAB
    ((hB w).mono fun x hx => congrArg (fun g : Tensor => ‖g‖ ^ 2) hx) h₀ h₁ herr hbalance'

end NavierStokes
