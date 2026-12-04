import AffineResidualBridge
import AncientGradient
import VectorPacketL2

/-!
# Rigidity from the full affine metric energy inequality

The inverse-frame energy and dissipation control the Euclidean snapshot and
its distributional derivatives. The energy inequality on finite time strips
then supplies the bounds used by compact ancient-orbit rigidity.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem chart_preserves_volume : MeasurePreserving (chart : V → Space) volume volume :=
  PiLp.volume_preserving_ofLp (Fin 3)

/-- The derivative in one coordinate direction encoded as a complex
    velocity vector. -/
noncomputable def affineGradientRow (i : Fin 3) (g : SpatialGradientTensor) : C³ :=
  WithLp.toLp 2 fun j => (g.ofLp (i, j) : ℂ)

theorem norm_sq_affineGradientRow_le (i : Fin 3) (g : SpatialGradientTensor) :
    ‖affineGradientRow i g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change (∑ j : Fin 3, ‖(g.ofLp (i, j) : ℂ)‖ ^ 2) ≤ ∑ k : Fin 3, ∑ j : Fin 3, ‖g.ofLp (k, j)‖ ^ 2
  simp only [Complex.norm_real]
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖g.ofLp (k, j)‖)
    (Finset.mem_univ i)

/-- Read one derivative direction of a real gradient tensor as a complex
    Euclidean velocity vector. -/
noncomputable def affineGradientRowCLM (i : Fin 3) : SpatialGradientTensor →L[ℝ] C³ := by
  refine ({ toFun := affineGradientRow i, map_add' := ?_, map_smul' := ?_ } :
    SpatialGradientTensor →ₗ[ℝ] C³).mkContinuous 1 ?_
  · intro g h
    apply PiLp.ext
    intro j
    exact Complex.ofReal_add (g.ofLp (i, j)) (h.ofLp (i, j))
  · intro c g
    apply PiLp.ext
    intro j
    change Complex.ofReal (c * g.ofLp (i, j)) = c • Complex.ofReal (g.ofLp (i, j))
    rw [Complex.real_smul, Complex.ofReal_mul]
  · intro g
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_affineGradientRow_le i g)

private theorem norm_sq_complexAffineVelocity_eq (w : Space) :
    ‖complexAffineVelocity w‖ ^ 2 = ‖chart.symm w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun r : ℝ => r ^ 2) (Complex.norm_real (w i))

set_option maxHeartbeats 600000 in
/-- Integrate the pointwise comparison of metric energy with Euclidean
    energy using the real representative of an `L²` snapshot. -/
theorem integrable_and_bounds_affineOneFormEnergy_of_snapshot
    {e : Space ≃L[ℝ] Space} {w : Space → Space} {u : AffinePacketVectorL2} {c C : ℝ}
    (hc : 0 ≤ c)
    (hpoint : ∀ v : V, c * ‖v‖ ^ 2 ≤ affineOneFormEnergy e (chart v) ∧
      affineOneFormEnergy e (chart v) ≤ C * ‖v‖ ^ 2)
    (hw : ∀ᵐ x ∂volume, u x = complexAffineVelocity (w (chart x))) :
    Integrable (fun x => affineOneFormEnergy e (w x)) volume ∧
      c * ‖u‖ ^ 2 ≤ (∫ x, affineOneFormEnergy e (w x)) ∧
        (∫ x, affineOneFormEnergy e (w x)) ≤ C * ‖u‖ ^ 2 := by
  let E (x : Space) := affineOneFormEnergy e (w x)
  let f (x : V) := E (chart x)
  have hbound : ∀ᵐ x ∂volume, c * ‖u x‖ ^ 2 ≤ f x ∧ f x ≤ C * ‖u x‖ ^ 2 := by
    filter_upwards [hw] with x hx
    rw [hx, norm_sq_complexAffineVelocity_eq]
    simpa only [f, E, ContinuousLinearEquiv.apply_symm_apply] using hpoint (chart.symm (w (chart x)))
  let realCoordinates (z : C³) : Space := fun i => (z.ofLp i).re
  have hcoord : Continuous realCoordinates := continuous_pi fun i =>
    Complex.continuous_re.comp (EuclideanSpace.proj i).continuous
  have hEnergy : Continuous (affineOneFormEnergy e) := by
    unfold affineOneFormEnergy squaredSpeed
    exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
      (((continuous_apply i).comp (spatialTranspose e.symm.toContinuousLinearMap).continuous).pow 2))
  have hmeas : AEStronglyMeasurable f (volume : Measure V) := by
    refine ((hEnergy.comp hcoord).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).congr ?_
    filter_upwards [hw] with x hx
    change affineOneFormEnergy e (realCoordinates (u x)) = affineOneFormEnergy e (w (chart x))
    rw [hx]
    rfl
  have hL2 : Integrable (fun x => ‖u x‖ ^ 2) (volume : Measure V) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hi := (hL2.const_mul C).mono' hmeas (hbound.mono fun x hx => by
    rw [Real.norm_of_nonneg ((mul_nonneg hc (sq_nonneg ‖u x‖)).trans hx.1)]
    exact hx.2)
  have hEq : (∫ x, f x) = ∫ x, E x := chart_preserves_volume.integral_comp
    chart.toHomeomorph.measurableEmbedding E
  have h₀ := integral_mono_ae (hL2.const_mul c) hi (hbound.mono fun _ hx => hx.1)
  have h₁ := integral_mono_ae hi (hL2.const_mul C) (hbound.mono fun _ hx => hx.2)
  rw [integral_const_mul, integral_sq_norm_lp_eq, hEq] at h₀
  rw [integral_const_mul, integral_sq_norm_lp_eq, hEq] at h₁
  exact ⟨(chart_preserves_volume.integrable_comp_emb chart.toHomeomorph.measurableEmbedding).mp hi, h₀, h₁⟩

/-- An integrable metric dissipation slice controls each derivative row
    of the gradient tensor in the physical coordinate chart. -/
theorem norm_sq_affineGradientRowLp_le_of_metric_slice
    {g : Space → SpatialGradientTensor} {G : AffinePacketVectorL2} {i : Fin 3}
    {d : Space → ℝ} {α : ℝ} (hα : 0 ≤ α) (hd : Integrable d volume)
    (hcoercive : ∀ y, α * ‖g y‖ ^ 2 ≤ d y)
    (hG : ∀ᵐ x ∂volume, G x = affineGradientRow i (g (chart x))) :
    α * ‖G‖ ^ 2 ≤ ∫ y, d y := by
  have hL2 : Integrable (fun x => ‖G x‖ ^ 2) (volume : Measure V) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have hi : Integrable (fun x => d (chart x)) (volume : Measure V) :=
    (chart_preserves_volume.integrable_comp_emb chart.toHomeomorph.measurableEmbedding).mpr hd
  have hle : ∀ᵐ x ∂volume, α * ‖G x‖ ^ 2 ≤ d (chart x) := hG.mono fun x hx => by
    rw [hx]
    exact (mul_le_mul_of_nonneg_left (norm_sq_affineGradientRow_le i _) hα).trans (hcoercive (chart x))
  have h := integral_mono_ae (hL2.const_mul α) hi hle
  rw [integral_const_mul, integral_sq_norm_lp_eq,
    chart_preserves_volume.integral_comp chart.toHomeomorph.measurableEmbedding d] at h
  exact h

set_option maxHeartbeats 500000 in
/-- The integrable metric dissipation makes each spatial derivative row
    square integrable on that time slice. -/
theorem memLp_affineGradientRow_of_metric_slice
    {g : Space → SpatialGradientTensor} {d : Space → ℝ} {α : ℝ}
    (hα : 0 < α) (hg : Measurable g) (hd : Integrable d volume)
    (hcoercive : ∀ y, α * ‖g y‖ ^ 2 ≤ d y) (i : Fin 3) :
    MemLp (fun x : V => affineGradientRow i (g (chart x))) 2 volume := by
  let row (x : V) := affineGradientRow i (g (chart x))
  have hr : AEStronglyMeasurable row (volume : Measure V) :=
    ((affineGradientRowCLM i).continuous.measurable.comp
      (hg.comp chart_preserves_volume.measurable)).aestronglyMeasurable
  have hi : Integrable (fun x : V => d (chart x) / α) volume :=
    (chart_preserves_volume.integrable_comp_of_integrable hd).div_const α
  apply (memLp_two_iff_integrable_sq_norm hr).mpr
  refine hi.mono' (hr.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (le_div_iff₀ hα).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (norm_sq_affineGradientRow_le i (g (chart x))) hα.le).trans (hcoercive _)

set_option maxHeartbeats 500000 in
/-- Fubini and inverse-frame coercivity give square-integrable gradient
    rows for almost every time of a strip. -/
theorem ae_memLp_affineGradientRows_of_metric_dissipation {μ : Measure ℝ} [SFinite μ]
    {F : ℝ → Space ≃L[ℝ] Space} {g : Spacetime → SpatialGradientTensor} {M : ℝ}
    (hframe : ∀ᵐ t ∂μ, ‖(F t).toContinuousLinearMap‖ ≤ M) (hg : Measurable g)
    (hd : Integrable
      (fun z : Spacetime => ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
      ((volume : Measure Space).prod μ)) :
    ∀ᵐ t ∂μ, ∀ i, MemLp (fun x : V => affineGradientRow i (g (chart x, t))) 2 volume := by
  obtain ⟨α, hα, hcoercive⟩ := exists_affineGradientTensor_coercivity M
  filter_upwards [hframe, hd.prod_left_ae] with t hFt hdt i
  exact memLp_affineGradientRow_of_metric_slice (g := fun x => g (x, t)) hα
    (hg.comp (measurable_id.prodMk measurable_const)) hdt
    (fun x => hcoercive (F t) (g (x, t)) hFt) i

set_option maxHeartbeats 1000000 in
/-- A compact ancient orbit with the full affine energy inequality is zero.
    The metric energy controls the snapshot, and the metric dissipation
    controls each actual distributional derivative on the time strip. -/
theorem ancient_zero_of_affine_metric_energy
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {u : ℝ → AffinePacketVectorL2} {W : Velocity}
    {G : ℝ → Fin 3 → AffinePacketVectorL2} {g : Spacetime → SpatialGradientTensor}
    {F : ℝ → Space ≃L[ℝ] Space} {ν M : ℝ} (hν : 0 < ν)
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hu : Measurable u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hgrad : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) (Lp.toTemperedDistribution (u t)) =
        Lp.toTemperedDistribution (G t i))
    (hrow : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), ∀ i, ∀ᵐ x ∂volume,
      G t i x = affineGradientRow i (g (chart x, t))) :
    let energy (t : ℝ) := ∫ x, affineOneFormEnergy (F t) (W (x, t))
    let d (z : Spacetime) := ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2
    (∀ s t : ℝ, s ≤ t → t ≤ 0 →
      let μ := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc s t))
      Integrable d μ ∧ energy t + ν * (∫ z, d z ∂μ) ≤ energy s) →
    ∀ t ≤ 0, u t = 0 := by
  intro energy d hbalance
  obtain ⟨c, C, hc, hC, hpoint⟩ := exists_affineOneFormEnergy_bounds M
  obtain ⟨α, hα, hcoercivity⟩ := exists_affineGradientTensor_coercivity M
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  have henergy (r : ℝ) (hr : r ≤ 0) :
      c * ‖u r‖ ^ 2 ≤ energy r ∧ energy r ≤ C * ‖u r‖ ^ 2 ∧ energy r ≤ C * K ^ 2 := by
    have h := (integrable_and_bounds_affineOneFormEnergy_of_snapshot
      (e := F r) (w := fun x => W (x, r)) (u := u r) hc.le
      (fun v => hpoint (F r) v (hframe r hr).1 (hframe r hr).2) (hW r hr)).2
    have hsize : ‖u r‖ ≤ K := hK _ (subset_closure ⟨r, hr, rfl⟩)
    exact ⟨h.1, h.2, h.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (u r)) hsize 2) hC)⟩
  let slice (r : ℝ) := ∫ x, d (x, r)
  let dissipation (r : ℝ) := slice r / α
  obtain ⟨test, hsep, htest⟩ := exists_separating_L2_gradient_tests (F := C³)
  refine ancient_zero_of_separating_tests_on_strips (energy := energy) (dissipation := dissipation)
    (mul_pos hν hα) hc hu hcompact test hsep ?_ henergy ?_ ?_
  · intro s t hst ht
    have hsub : (volume : Measure ℝ).restrict (Ioc s t) ≤ volume.restrict (Iic 0) :=
      Measure.restrict_mono (fun _ hr => hr.2.trans ht) le_rfl
    have hr₀ : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc s t), r ≤ 0 :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => hr.2.trans ht
    have hslice := (hbalance s t hst ht).1.prod_left_ae
    filter_upwards [ae_mono hsub hgrad, ae_mono hsub hrow, hr₀, hslice] with r hgr hrg hr hdi θ
    have hbound := norm_sq_affineGradientRowLp_le_of_metric_slice
      (g := fun x => g (x, r)) (G := G r θ.1) (i := θ.1) hα.le hdi
      (fun x => hcoercivity (F r) (g (x, r)) (hframe r hr).1) (hrg θ.1)
    refine (htest (u r) (G r) hgr θ).trans ?_
    change ‖G r θ.1‖ ^ 2 ≤ (∫ x, d (x, r)) / α
    exact (le_div_iff₀ hα).mpr (by simpa only [mul_comm] using hbound)
  · intro s t hst ht
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    exact (hbalance s t hst ht).1.integral_prod_right.div_const α
  · intro s t hst ht
    have h := hbalance s t hst ht
    change energy t + (ν * α) * (∫ r in s..t, slice r / α) ≤ energy s
    rw [intervalIntegral.integral_div, intervalIntegral.integral_of_le hst]
    have heq : (ν * α) * ((∫ r in Ioc s t, slice r) / α) =
        ν * (∫ z, d z ∂(volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc s t))) := by
      rw [integral_prod_symm d h.1]
      change (ν * α) * ((∫ r in Ioc s t, slice r) / α) = ν * (∫ r in Ioc s t, slice r)
      field_simp [hα.ne']
    rw [heq]
    exact h.2

end NavierStokes
