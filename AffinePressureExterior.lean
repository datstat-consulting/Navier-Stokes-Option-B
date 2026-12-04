import AffinePeriodicPressureTail
import PeriodicPressureRepresentation

/-!
# Exterior pressure jets in the affine chart

The exterior kernel retains the linear change of metric. Differentiating
its stress integral twice gives the sixth-power tail weight and identifies
the subtraction with the first spatial jet of the exterior pressure gradient.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev exteriorPressureChart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The linear part of the affine chart in Euclidean coordinates, before dilation. -/
noncomputable def euclideanPressureFrame (A : Space ≃L[ℝ] Space) : V ≃L[ℝ] V :=
  (exteriorPressureChart.trans A).trans exteriorPressureChart.symm

private theorem continuousOn_inverse_norm_power {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ContinuousOn (fun y : V => ‖y‖⁻¹ ^ n) (Metric.ball (0 : V) (2 * R))ᶜ := by
  refine (continuous_norm.continuousOn.inv₀ fun y hy => ?_).pow n
  have h : 2 * R ≤ ‖y‖ := by
    simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy
  exact ne_of_gt ((by positivity : 0 < 2 * R).trans_le h)

private theorem integrableOn_inverse_norm_power {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 4 ≤ n) :
    IntegrableOn (fun y : V => ‖y‖⁻¹ ^ n) (Metric.ball (0 : V) (2 * R))ᶜ := by
  let A := (Metric.ball (0 : V) (2 * R))ᶜ
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet.compl
  have hn' : (Module.finrank ℝ V : ℝ) < (n : ℝ) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (by omega : 3 < n)
  have hi : Integrable (fun y : V => (1 + ‖y‖)⁻¹ ^ n) := by
    have he (y : V) : (1 + ‖y‖) ^ (-(n : ℝ)) = (1 + ‖y‖)⁻¹ ^ n := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
    simpa only [he] using (integrable_one_add_norm (μ := (volume : Measure V)) hn')
  let b := (1 + (2 * R)⁻¹) ^ n
  refine ((hi.const_mul b).integrableOn (s := A)).mono'
    ((continuousOn_inverse_norm_power hR n).aestronglyMeasurable hA) ?_
  filter_upwards [ae_restrict_mem hA] with y hy
  have hy₁ : 2 * R ≤ ‖y‖ := by
    simpa only [A, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy
  have hy₀ : 0 < ‖y‖ := (by positivity : 0 < 2 * R).trans_le hy₁
  have hinv : ‖y‖⁻¹ ≤ (1 + (2 * R)⁻¹) * (1 + ‖y‖)⁻¹ := by
    apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + ‖y‖)).mpr
    rw [mul_add, mul_one, inv_mul_cancel₀ hy₀.ne', add_comm ‖y‖⁻¹]
    exact add_le_add_right ((inv_le_inv₀ hy₀ (by positivity)).mpr hy₁) 1
  change ‖‖y‖⁻¹ ^ n‖ ≤ b * (1 + ‖y‖)⁻¹ ^ n
  rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hinv n

private theorem inverse_norm_sub_le_twice {R : ℝ} (hR : 0 < R) {x y : V}
    (hx : ‖x‖ ≤ R) (hy : y ∈ (Metric.ball (0 : V) (2 * R))ᶜ) :
    x - y ≠ 0 ∧ ‖x - y‖⁻¹ ≤ 2 * ‖y‖⁻¹ := by
  have hy₁ : 2 * R ≤ ‖y‖ := by
    simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy
  have hn := norm_sub_norm_le y x
  rw [norm_sub_rev y x] at hn
  have hsep : ‖y‖ / 2 ≤ ‖x - y‖ := by linarith
  have hd : 0 < ‖y‖ / 2 := by linarith
  refine ⟨norm_pos_iff.mp (hd.trans_le hsep), ?_⟩
  calc
    _ ≤ (‖y‖ / 2)⁻¹ := (inv_le_inv₀ (hd.trans_le hsep) hd).2 hsep
    _ = _ := by rw [inv_div, div_eq_mul_inv]

/-- Exterior stress convolution in the spatial chart, for a single tensor entry. -/
noncomputable def exteriorStressConvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : V → E) (R : ℝ) (S : V → ℝ) (x : V) : E :=
  ∫ y in (Metric.ball (0 : V) (2 * R))ᶜ, S y • K (x - y)

private theorem hasFDerivAt_exteriorStressConvolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : V → E}
    (hK : ∀ z ≠ 0, ContDiffAt ℝ ∞ K z) {n : ℕ} (hn : 4 ≤ n)
    {C₀ C₁ M : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M)
    (hval : ∀ z ≠ 0, ‖K z‖ ≤ C₀ * ‖z‖⁻¹ ^ n)
    (hderiv : ∀ z ≠ 0, ‖fderiv ℝ K z‖ ≤ C₁ * ‖z‖⁻¹ ^ (n + 1))
    {R : ℝ} (hR : 0 < R) {S : V → ℝ} (hS : Continuous S) (hSbound : ∀ y, ‖S y‖ ≤ M)
    {x : V} (hx : ‖x‖ < R) :
    HasFDerivAt (exteriorStressConvolution K R S)
      (exteriorStressConvolution (fderiv ℝ K) R S x) x := by
  let A := (Metric.ball (0 : V) (2 * R))ᶜ
  let O := Metric.ball (0 : V) R
  let μ := (volume : Measure V).restrict A
  let F (z y : V) := S y • K (z - y)
  let F' (z y : V) := S y • fderiv ℝ K (z - y)
  let B₀ (y : V) := (M * C₀ * 2 ^ n) * ‖y‖⁻¹ ^ n
  let B₁ (y : V) := (M * C₁ * 2 ^ (n + 1)) * ‖y‖⁻¹ ^ (n + 1)
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet.compl
  have hO : O ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by simpa only [O, Metric.mem_ball, dist_zero_right] using hx)
  have hsep (z y : V) (hz : z ∈ O) (hy : y ∈ A) := inverse_norm_sub_le_twice hR
    ((show ‖z‖ < R by simpa only [O, Metric.mem_ball, dist_zero_right] using hz).le) hy
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ O := hO
  have hFmeas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) μ := hnear.mono fun z hz => by
    have hc : ContinuousOn (fun y => K (z - y)) A := by
      intro y hy
      exact ((hK _ (hsep z y hz hy).1).continuousAt.comp
        (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    exact hS.aestronglyMeasurable.smul (hc.aestronglyMeasurable hA)
  have hF'meas : AEStronglyMeasurable (F' x) μ := by
    have hc : ContinuousOn (fun y => fderiv ℝ K (x - y)) A := by
      intro y hy
      exact (((hK _ (hsep x y (by simpa only [O, Metric.mem_ball, dist_zero_right] using hx) hy).1).fderiv_right
        (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    exact hS.aestronglyMeasurable.smul (hc.aestronglyMeasurable hA)
  have hB₀ : Integrable B₀ μ := (integrableOn_inverse_norm_power hR hn).const_mul _
  have hB₁ : Integrable B₁ μ := (integrableOn_inverse_norm_power hR (show 4 ≤ n + 1 by omega)).const_mul _
  have hFint : Integrable (F x) μ := by
    have hex : x ∈ O := by simpa only [O, Metric.mem_ball, dist_zero_right] using hx
    have hc : ContinuousOn (fun y => K (x - y)) A := by
      intro y hy
      exact ((hK _ (hsep x y hex hy).1).continuousAt.comp
        (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    apply hB₀.mono' (hS.aestronglyMeasurable.smul (hc.aestronglyMeasurable hA))
    filter_upwards [ae_restrict_mem hA] with y hy
    obtain ⟨hy₀, hdist⟩ := hsep x y hex hy
    have hp := pow_le_pow_left₀ (by positivity) hdist n
    calc
      ‖F x y‖ = ‖S y‖ * ‖K (x - y)‖ := norm_smul _ _
      _ ≤ M * (C₀ * (2 * ‖y‖⁻¹) ^ n) := mul_le_mul (hSbound y)
        ((hval _ hy₀).trans (mul_le_mul_of_nonneg_left hp hC₀)) (norm_nonneg _) hM
      _ = B₀ y := by dsimp only [B₀]; rw [mul_pow]; ring
  have hF'bound : ∀ᵐ y ∂μ, ∀ z ∈ O, ‖F' z y‖ ≤ B₁ y := by
    filter_upwards [ae_restrict_mem hA] with y hy z hz
    obtain ⟨hy₀, hdist⟩ := hsep z y hz hy
    have hp := pow_le_pow_left₀ (by positivity) hdist (n + 1)
    calc
      ‖F' z y‖ = ‖S y‖ * ‖fderiv ℝ K (z - y)‖ := norm_smul _ _
      _ ≤ M * (C₁ * (2 * ‖y‖⁻¹) ^ (n + 1)) := mul_le_mul (hSbound y)
        ((hderiv _ hy₀).trans (mul_le_mul_of_nonneg_left hp hC₁)) (norm_nonneg _) hM
      _ = B₁ y := by dsimp only [B₁]; rw [mul_pow]; ring
  have hFderiv : ∀ᵐ y ∂μ, ∀ z ∈ O, HasFDerivAt (fun z => F z y) (F' z y) z := by
    filter_upwards [ae_restrict_mem hA] with y hy z hz
    have h := ((hK _ (hsep z y hz hy).1).differentiableAt (by simp)).hasFDerivAt
    have hs := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const y
    simpa only [F, F', Function.comp_apply, ContinuousLinearMap.comp_id] using (h.comp z hs).const_smul (S y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hO hFmeas hFint hF'meas hF'bound hB₁ hFderiv

private theorem frame_apply_ne_zero (D : V ≃L[ℝ] V) {x : V} (hx : x ≠ 0) : D x ≠ 0 := by
  simpa only [map_zero] using D.injective.ne hx

private theorem norm_inv_frame_apply_le (D : V ≃L[ℝ] V) {x : V} (hx : x ≠ 0) :
    ‖D x‖⁻¹ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖x‖⁻¹ := by
  have hx₀ := norm_pos_iff.mpr hx
  have hDx : 0 < ‖D x‖ := norm_pos_iff.mpr (frame_apply_ne_zero D hx)
  apply (le_mul_inv_iff₀ hx₀).mpr
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hDx]
  simpa only [ContinuousLinearEquiv.coe_coe, D.symm_apply_apply] using
    D.symm.toContinuousLinearMap.le_opNorm (D x)

private theorem contDiffAt_newtonKernel_comp_frame (i j k : Fin 3) (D : V ≃L[ℝ] V)
    {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (newtonPressureGradientKernel i j k ∘ D) x :=
  (contDiffAt_newtonPressureGradientKernel i j k (frame_apply_ne_zero D hx)).comp x
    D.toContinuousLinearMap.contDiff.contDiffAt

private theorem fderiv_newtonKernel_comp_frame (i j k : Fin 3) (D : V ≃L[ℝ] V)
    {x : V} (hx : x ≠ 0) :
    fderiv ℝ (newtonPressureGradientKernel i j k ∘ D) x =
      (fderiv ℝ (newtonPressureGradientKernel i j k) (D x)).comp D.toContinuousLinearMap := by
  have h := ((contDiffAt_newtonPressureGradientKernel i j k (frame_apply_ne_zero D hx)).differentiableAt
    (by simp)).hasFDerivAt
  exact (h.comp x D.toContinuousLinearMap.hasFDerivAt).fderiv

private theorem exists_newtonKernel_comp_frame_bounds (i j k : Fin 3) :
    ∃ C ≥ (0 : ℝ), ∀ (D : V ≃L[ℝ] V) (x : V), x ≠ 0 →
      let K := newtonPressureGradientKernel i j k ∘ D
      let L := ‖D.toContinuousLinearMap‖
      let N := ‖D.symm.toContinuousLinearMap‖
      ‖K x‖ ≤ (C * N ^ 4) * ‖x‖⁻¹ ^ 4 ∧
      ‖fderiv ℝ K x‖ ≤ (C * L * N ^ 5) * ‖x‖⁻¹ ^ 5 ∧
      ‖fderiv ℝ (fderiv ℝ K) x‖ ≤ (C * L ^ 2 * N ^ 6) * ‖x‖⁻¹ ^ 6 := by
  obtain ⟨C₀, hC₀, hK₀⟩ := exists_norm_newtonPressureGradientKernel_le i j k
  obtain ⟨C₁, hC₁, hK₁⟩ := exists_norm_newtonPressureGradientKernel_fderiv_le i j k
  obtain ⟨C₂, _, hK₂⟩ := exists_norm_newtonPressureGradientKernel_hessian_le i j k
  let C := max C₀ (max C₁ C₂)
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  have hC₁' : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂' : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro D x hx K L N
  let K₀ := newtonPressureGradientKernel i j k
  have hxD : D x ≠ 0 := frame_apply_ne_zero D hx
  have hInv (m : ℕ) : ‖D x‖⁻¹ ^ m ≤ N ^ m * ‖x‖⁻¹ ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (norm_inv_frame_apply_le D hx) m
  have hB₀ : ‖K₀ (D x)‖ ≤ C * (N ^ 4 * ‖x‖⁻¹ ^ 4) :=
    ((hK₀ _ hxD).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
      (mul_le_mul_of_nonneg_left (hInv 4) hC)
  have hB₁ : ‖fderiv ℝ K₀ (D x)‖ ≤ C * (N ^ 5 * ‖x‖⁻¹ ^ 5) :=
    ((hK₁ _ hxD).trans (mul_le_mul_of_nonneg_right hC₁' (by positivity))).trans
      (mul_le_mul_of_nonneg_left (hInv 5) hC)
  have hB₂ : ‖fderiv ℝ (fderiv ℝ K₀) (D x)‖ ≤ C * (N ^ 6 * ‖x‖⁻¹ ^ 6) :=
    ((hK₂ _ hxD).trans (mul_le_mul_of_nonneg_right hC₂' (by positivity))).trans
      (mul_le_mul_of_nonneg_left (hInv 6) hC)
  refine ⟨hB₀.trans_eq (mul_assoc _ _ _).symm, ?_, ?_⟩
  · rw [show K = newtonPressureGradientKernel i j k ∘ D from rfl, fderiv_newtonKernel_comp_frame i j k D hx]
    calc
      _ ≤ ‖fderiv ℝ K₀ (D x)‖ * L := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * (N ^ 5 * ‖x‖⁻¹ ^ 5)) * L := mul_le_mul_of_nonneg_right hB₁ (norm_nonneg _)
      _ = _ := by ring
  · let P := (ContinuousLinearMap.compL ℝ V V ℝ).flip D.toContinuousLinearMap
    have hP : ‖P‖ ≤ L := by
      apply P.opNorm_le_bound (norm_nonneg _)
      intro B
      change ‖B.comp D.toContinuousLinearMap‖ ≤ _
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (mul_comm _ _)
    have hfd : DifferentiableAt ℝ (fderiv ℝ K₀) (D x) :=
      ((contDiffAt_newtonPressureGradientKernel i j k hxD).fderiv_right
        (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt (by simp)
    have h₂ := P.hasFDerivAt.comp x (hfd.hasFDerivAt.comp x D.toContinuousLinearMap.hasFDerivAt)
    have hnear : ∀ᶠ z : V in 𝓝 x, z ≠ 0 := isOpen_ne.mem_nhds hx
    have hEq : (fun z => P (fderiv ℝ K₀ (D z))) =ᶠ[𝓝 x] fderiv ℝ K :=
      hnear.mono fun z hz => (fderiv_newtonKernel_comp_frame i j k D hz).symm
    rw [(h₂.congr_of_eventuallyEq hEq.symm).fderiv]
    calc
      _ ≤ ‖P‖ * ‖(fderiv ℝ (fderiv ℝ K₀) (D x)).comp D.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L * (‖fderiv ℝ (fderiv ℝ K₀) (D x)‖ * L) := mul_le_mul hP
        (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity) (norm_nonneg _)
      _ ≤ L * ((C * (N ^ 6 * ‖x‖⁻¹ ^ 6)) * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

private theorem exists_norm_le_affinePressureStressPullback (scale : ℝ) (c : Space) (A : Space ≃L[ℝ] Space)
    {S : Space → ℝ} (hS : Continuous S) (hper : PeriodicScalar S) :
    ∃ M ≥ 0, ∀ y, ‖affinePressureStressPullback scale c A S y‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_periodicTorusLift hper hS).continuousOn
  have hbound (z : Space) : ‖S z‖ ≤ M := by
    simpa only [periodicTorusLift_torusPoint hper] using hM (torusPoint z) (mem_univ _)
  refine ⟨scale⁻¹ ^ 2 * M, mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans (hbound 0)), fun y => ?_⟩
  rw [affinePressureStressPullback, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hbound _) (sq_nonneg _)

/-- A component of the exterior physical pressure gradient in the normalized chart,
    with the pressure and spatial dilations included. -/
noncomputable def affineExteriorPressureGradient (i j k : Fin 3) (scale : ℝ) (c : Space)
    (A : Space ≃L[ℝ] Space) (R : ℝ) (S : Space → ℝ) (x : V) : ℝ :=
  exteriorStressConvolution (newtonPressureGradientKernel i j k ∘ euclideanPressureFrame A) R
    (affinePressureStressPullback scale c A S) x

/-- The remainder after subtraction of the actual first jet uses the periodic
    stress mass and the inverse sixth-power weight. At frequency `R²`, that
    weight contributes a factor of `R⁻⁴` on a fixed interior ball. -/
theorem exists_affineExteriorPressureGradient_jet_bound (i j k : Fin 3) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → ∀ (c : Space) (A : Space ≃L[ℝ] Space),
      LinearMap.det A.toLinearEquiv.toLinearMap = 1 → ∀ {L : ℝ}, ‖A.toContinuousLinearMap‖ ≤ L →
      ∀ {S : Space → ℝ}, Continuous S → PeriodicScalar S →
      ∀ {E : ℝ}, cellIntegral c (fun z => ‖S z‖) ≤ E → ∀ x : V, ‖x‖ < R →
      let D := euclideanPressureFrame A
      let G := affineExteriorPressureGradient i j k (R ^ 2) c A R S
      let F (z : V) := G z - G 0 - fderiv ℝ G 0 z
      let B := C * ‖D.toContinuousLinearMap‖ ^ 2 * ‖D.symm.toContinuousLinearMap‖ ^ 6 *
        ((4 * L + 3) ^ 3 * E * R⁻¹ ^ 4 / 4)
      DifferentiableAt ℝ G x ∧ DifferentiableAt ℝ (fderiv ℝ G) x ∧
        ‖F x‖ ≤ B * ‖x‖ ^ 2 ∧ ‖fderiv ℝ F x‖ ≤ B * ‖x‖ := by
  obtain ⟨C, hC, hK⟩ := exists_newtonKernel_comp_frame_bounds i j k
  refine ⟨C * 2 ^ 6, by positivity, ?_⟩
  intro R hR c A hA L hL S hS hper E hE x hx D G F B
  let K := newtonPressureGradientKernel i j k ∘ D
  let W := affinePressureStressPullback (R ^ 2) c A S
  let L₀ := ‖D.toContinuousLinearMap‖
  let N := ‖D.symm.toContinuousLinearMap‖
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨M, hM, hWbound⟩ := exists_norm_le_affinePressureStressPullback (R ^ 2) c A hS hper
  have hW := continuous_affinePressureStressPullback (scale := R ^ 2) c A hS
  have hsm (z : V) (hz : z ≠ 0) : ContDiffAt ℝ ∞ K z :=
    contDiffAt_newtonKernel_comp_frame i j k D hz
  have hfirst (z : V) (hz : ‖z‖ < R) :
      HasFDerivAt G (exteriorStressConvolution (fderiv ℝ K) R W z) z :=
    hasFDerivAt_exteriorStressConvolution hsm le_rfl
      (show 0 ≤ C * N ^ 4 by positivity) (show 0 ≤ C * L₀ * N ^ 5 by positivity) hM
      (fun y hy => (hK D y hy).1) (fun y hy => (hK D y hy).2.1) hR₀ hW hWbound hz
  have hsecond (z : V) (hz : ‖z‖ < R) :
      HasFDerivAt (fderiv ℝ G) (exteriorStressConvolution (fderiv ℝ (fderiv ℝ K)) R W z) z := by
    have h := hasFDerivAt_exteriorStressConvolution
      (fun y hy => (hsm y hy).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))
      (show 4 ≤ 5 by norm_num) (show 0 ≤ C * L₀ * N ^ 5 by positivity)
      (show 0 ≤ C * L₀ ^ 2 * N ^ 6 by positivity) hM
      (fun y hy => (hK D y hy).2.1) (fun y hy => (hK D y hy).2.2) hR₀ hW hWbound hz
    have hnear : ∀ᶠ y : V in 𝓝 z, y ∈ Metric.ball (0 : V) R :=
      Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
    refine h.congr_of_eventuallyEq (hnear.mono fun y hy => ?_)
    exact (hfirst y (by simpa only [Metric.mem_ball, dist_zero_right] using hy)).fderiv
  obtain ⟨hint, htail⟩ := integrableOn_and_integral_affinePressureStress_tail_le_at_square_scale
    hR c A hA hL hS hper hE
  have hH (z : V) (hz : ‖z‖ < R) : ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ B := by
    let U := (Metric.ball (0 : V) (2 * R))ᶜ
    let D₀ := C * 2 ^ 6 * L₀ ^ 2 * N ^ 6
    have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
    have hB : IntegrableOn (fun y => D₀ * (‖y‖⁻¹ ^ 6 * ‖W y‖)) U := hint.const_mul D₀
    rw [(hsecond z hz).fderiv]
    calc
      _ ≤ ∫ y in U, D₀ * (‖y‖⁻¹ ^ 6 * ‖W y‖) := by
        apply norm_integral_le_of_norm_le hB
        filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.compl : MeasurableSet U)] with y hy
        obtain ⟨hy₀, hdist⟩ := inverse_norm_sub_le_twice hR₀ hz.le hy
        have hpow := pow_le_pow_left₀ (by positivity) hdist 6
        calc
          ‖W y • fderiv ℝ (fderiv ℝ K) (z - y)‖ ≤ ‖W y‖ * ‖fderiv ℝ (fderiv ℝ K) (z - y)‖ :=
            ContinuousLinearMap.opNorm_smul_le _ _
          _ ≤ ‖W y‖ * ((C * L₀ ^ 2 * N ^ 6) * (2 * ‖y‖⁻¹) ^ 6) :=
            mul_le_mul_of_nonneg_left (((hK D _ hy₀).2.2).trans
              (mul_le_mul_of_nonneg_left hpow (by positivity))) (norm_nonneg _)
          _ = _ := by dsimp only [D₀]; rw [mul_pow]; ring
      _ = D₀ * (∫ y in U, ‖y‖⁻¹ ^ 6 * ‖W y‖) := integral_const_mul _ _
      _ ≤ B := mul_le_mul_of_nonneg_left htail hD₀
  have hzR (z : V) (hz : z ∈ Metric.closedBall (0 : V) ‖x‖) : ‖z‖ < R :=
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ ‖x‖).trans_lt hx
  obtain ⟨hval, hgrad⟩ := norm_taylorRemainder_and_fderiv_le x
    (fun z hz => (hfirst z (hzR z hz)).differentiableAt)
    (fun z hz => (hsecond z (hzR z hz)).differentiableAt) (fun z hz => hH z (hzR z hz))
  exact ⟨(hfirst x hx).differentiableAt, (hsecond x hx).differentiableAt, hval, hgrad⟩

/-- The affine position, with both its source and target expressed in Euclidean coordinates. -/
noncomputable def affineExteriorPressurePosition (scale : ℝ) (c : Space) (A : Space ≃L[ℝ] Space)
    (x : V) : V := exteriorPressureChart.symm (affinePosition scale c A (exteriorPressureChart x))

private theorem affineExteriorPressurePosition_apply (scale : ℝ) (c : Space) (A : Space ≃L[ℝ] Space)
    (x : V) :
    affineExteriorPressurePosition scale c A x =
      scale⁻¹ • euclideanPressureFrame A x + exteriorPressureChart.symm c := by
  simp only [affineExteriorPressurePosition, affinePosition, euclideanPressureFrame,
    ContinuousLinearEquiv.trans_apply, map_add, map_smul]

private theorem affineExteriorPressurePosition_sub (scale : ℝ) (c : Space) (A : Space ≃L[ℝ] Space)
    (x y : V) :
    affineExteriorPressurePosition scale c A x - affineExteriorPressurePosition scale c A y =
      scale⁻¹ • euclideanPressureFrame A (x - y) := by
  simp only [affineExteriorPressurePosition_apply, map_sub, smul_sub]
  abel

private theorem continuous_affineExteriorPressurePosition (scale : ℝ) (c : Space) (A : Space ≃L[ℝ] Space) :
    Continuous (affineExteriorPressurePosition scale c A) := by
  simpa only [affineExteriorPressurePosition_apply] using
    ((continuous_const (y := scale⁻¹)).smul (euclideanPressureFrame A).continuous).add
      (continuous_const (y := exteriorPressureChart.symm c))

private theorem affineExteriorPressurePosition_map_volume {scale : ℝ} (hs : 0 < scale) (c : Space)
    (A : Space ≃L[ℝ] Space) (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1) :
    Measure.map (affineExteriorPressurePosition scale c A) volume = ENNReal.ofReal (scale ^ 3) • volume := by
  have hChart : MeasurePreserving (exteriorPressureChart : V → Space) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hInv : Measure.map (exteriorPressureChart.symm : Space → V) volume = volume := by
    rw [← hChart.map_eq, Measure.map_map exteriorPressureChart.symm.continuous.measurable hChart.measurable,
      show (exteriorPressureChart.symm : Space → V) ∘ exteriorPressureChart = id from
        funext exteriorPressureChart.symm_apply_apply, Measure.map_id]
  have hmAff : Measurable (affinePosition scale c A) :=
    ((continuous_const.smul A.continuous).add continuous_const).measurable
  change Measure.map ((exteriorPressureChart.symm : Space → V) ∘ (affinePosition scale c A ∘ exteriorPressureChart))
    volume = _
  rw [← Measure.map_map exteriorPressureChart.symm.continuous.measurable (hmAff.comp hChart.measurable),
    ← Measure.map_map hmAff hChart.measurable, hChart.map_eq, affinePosition_map_volume hs c A hA,
    Measure.map_smul, hInv]

private theorem measurableSet_image_affineExteriorPressurePosition {scale : ℝ} (hs : 0 < scale) (c : Space)
    (A : Space ≃L[ℝ] Space) {U : Set V} (hU : MeasurableSet U) :
    MeasurableSet (affineExteriorPressurePosition scale c A '' U) ∧
      affineExteriorPressurePosition scale c A ⁻¹' (affineExteriorPressurePosition scale c A '' U) = U := by
  let P := affineExteriorPressurePosition scale c A
  let D := euclideanPressureFrame A
  let Q (v : V) := D.symm (scale • (v - exteriorPressureChart.symm c))
  have hQ : Continuous Q := D.symm.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const))
  have hQP (y : V) : Q (P y) = y := by
    change D.symm (scale • (affineExteriorPressurePosition scale c A y - exteriorPressureChart.symm c)) = y
    rw [affineExteriorPressurePosition_apply, add_sub_cancel_right, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul, D.symm_apply_apply]
  have hPQ (v : V) : P (Q v) = v := by
    change affineExteriorPressurePosition scale c A (Q v) = v
    rw [affineExteriorPressurePosition_apply]
    change scale⁻¹ • D (D.symm (scale • (v - exteriorPressureChart.symm c))) + exteriorPressureChart.symm c = v
    rw [D.apply_symm_apply, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, sub_add_cancel]
  have hImage : P '' U = Q ⁻¹' U := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      change Q (P y) ∈ U
      rwa [hQP]
    · intro hv
      exact ⟨Q v, hv, hPQ v⟩
  constructor
  · change MeasurableSet (P '' U)
    rw [hImage]
    exact hQ.measurable hU
  · change P ⁻¹' (P '' U) = U
    rw [hImage]
    ext y
    change Q (P y) ∈ U ↔ y ∈ U
    rw [hQP]

theorem measurable_newtonPressureGradientKernel (i j k : Fin 3) :
    Measurable (newtonPressureGradientKernel i j k) := by
  classical
  let K := newtonPressureGradientKernel i j k
  let Z : Set V := {0}ᶜ
  have hc : ContinuousOn K Z := by
    intro z hz
    have hne : z ≠ 0 := by simpa only [Z, mem_compl_iff, mem_singleton_iff] using hz
    exact (contDiffAt_newtonPressureGradientKernel i j k hne).continuousAt.continuousWithinAt
  have hMeas := hc.measurable_piecewise (g := fun _ : V => K 0) continuousOn_const
    (measurableSet_singleton (0 : V)).compl
  convert hMeas using 1
  funext z
  by_cases hz : z = 0
  · subst z
    simp [Z, K]
  · exact (Set.piecewise_eq_of_mem Z _ _ hz).symm

/-- Pulling the physical exterior Newton integral back to an affine chart
    gives the deformed kernel acting on the velocity-scaled stress. -/
theorem affineExteriorPressureGradient_eq_physicalIntegral (i j k : Fin 3)
    {scale : ℝ} (hs : 0 < scale) (c : Space) (A : Space ≃L[ℝ] Space)
    (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1) {R : ℝ} (hR : 0 < R)
    {S : Space → ℝ} (hS : Continuous S) {x : V} (hx : ‖x‖ ≤ R) :
    let P := affineExteriorPressurePosition scale c A
    let Ω := P '' (Metric.ball (0 : V) (2 * R))ᶜ
    affineExteriorPressureGradient i j k scale c A R S x =
      scale⁻¹ ^ 3 * ∫ v in Ω, newtonPressureGradientKernel i j k (P x - v) * S (exteriorPressureChart v) := by
  intro P Ω
  let U := (Metric.ball (0 : V) (2 * R))ᶜ
  let D := euclideanPressureFrame A
  let K := newtonPressureGradientKernel i j k
  let W := affinePressureStressPullback scale c A S
  let f (v : V) := K (P x - v) * S (exteriorPressureChart v)
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet.compl
  obtain ⟨hΩ, hpre⟩ := measurableSet_image_affineExteriorPressurePosition hs c A hU
  have hf : Measurable f :=
    ((measurable_newtonPressureGradientKernel i j k).comp (measurable_const.sub measurable_id)).mul
      (hS.measurable.comp exteriorPressureChart.continuous.measurable)
  have hmap := setIntegral_map (μ := (volume : Measure V)) hΩ
    (hf.aestronglyMeasurable (μ := Measure.map P volume))
    (continuous_affineExteriorPressurePosition scale c A).measurable.aemeasurable
  have hm : (∫ y in U, f (P y)) = scale ^ 3 * ∫ v in Ω, f v := by
    rw [affineExteriorPressurePosition_map_volume hs c A hA, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ scale ^ 3), hpre, smul_eq_mul] at hmap
    exact hmap.symm
  have hcalc : (∫ y in U, f (P y)) = scale ^ 6 * affineExteriorPressureGradient i j k scale c A R S x := by
    calc
      _ = ∫ y in U, scale ^ 6 * (W y • K (D (x - y))) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hU] with y hy
        have hneq := frame_apply_ne_zero D (inverse_norm_sub_le_twice hR hx hy).1
        have hHom : K (scale⁻¹ • D (x - y)) = scale ^ 4 • K (D (x - y)) := by
          simpa only [inv_inv, K] using newtonPressureGradientKernel_homogeneous i j k (scale⁻¹)
            (inv_pos.mpr hs) (D (x - y)) hneq
        change K (affineExteriorPressurePosition scale c A x - affineExteriorPressurePosition scale c A y) *
          S (exteriorPressureChart (P y)) = _
        rw [affineExteriorPressurePosition_sub]
        change K (scale⁻¹ • D (x - y)) * S (exteriorPressureChart (P y)) = _
        rw [hHom]
        simp only [W, affinePressureStressPullback, P, affineExteriorPressurePosition,
          ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]
        field_simp [hs.ne']
      _ = _ := integral_const_mul _ _
  change affineExteriorPressureGradient i j k scale c A R S x = scale⁻¹ ^ 3 * ∫ v in Ω, f v
  calc
    _ = (scale ^ 6)⁻¹ * (scale ^ 6 * affineExteriorPressureGradient i j k scale c A R S x) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
    _ = _ := by rw [← hcalc, hm, inv_pow]; field_simp [hs.ne']

/-- The affine exterior pressure-gradient component after summing over the stress tensor. -/
noncomputable def affineExteriorPressureGradientOfStress (scale : ℝ) (c : Space)
    (A : Space ≃L[ℝ] Space) (R : ℝ) (S : Fin 3 → Fin 3 → Space → ℝ) (k : Fin 3) (x : V) : ℝ :=
  ∑ a : Fin 3 × Fin 3, affineExteriorPressureGradient a.1 a.2 k scale c A R (S a.1 a.2) x

theorem affineExteriorPressureGradientOfStress_eq_newtonPeriodicStressGradientOn
    {scale : ℝ} (hs : 0 < scale) (c : Space) (A : Space ≃L[ℝ] Space)
    (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1) {R : ℝ} (hR : 0 < R)
    {S : Fin 3 → Fin 3 → Space → ℝ} (hS : ∀ i j, Continuous (S i j))
    (k : Fin 3) {x : V} (hx : ‖x‖ ≤ R) :
    let P := affineExteriorPressurePosition scale c A
    let Ω := P '' (Metric.ball (0 : V) (2 * R))ᶜ
    (affineExteriorPressureGradientOfStress scale c A R S k x : ℂ) =
      (↑(scale⁻¹ ^ 3) : ℂ) *
        newtonPeriodicStressGradientOn Ω (fun i j v => (S i j v : ℂ)) k (P x) := by
  intro P Ω
  simp only [affineExteriorPressureGradientOfStress, newtonPeriodicStressGradientOn,
    Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [affineExteriorPressureGradient_eq_physicalIntegral a.1 a.2 k hs c A hA hR (hS a.1 a.2) hx,
    Complex.ofReal_mul]
  congr 1
  exact (by simpa only [Complex.ofReal_mul] using
    (integral_complex_ofReal (μ := volume.restrict Ω)
      (f := fun v => newtonPressureGradientKernel a.1 a.2 k (P x - v) * S a.1 a.2 (exteriorPressureChart v))).symm)

/-- In the affine chart the regularized local stress integral converges to the
    normalized physical pressure-gradient component minus its exterior Newton part. -/
theorem SolvesOn.tendsto_affineLocalPressureGradient
    {T t ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (ht : t ∈ Ico 0 T)
    {scale : ℝ} (hs : 0 < scale) (c : Space) (A : Space ≃L[ℝ] Space)
    (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1) {R : ℝ} (hR : 0 < R)
    (k : Fin 3) {x : V} (hx : ‖x‖ ≤ R) :
    let S (i j : Fin 3) (z : Space) := u (z, t) j * u (z, t) i
    let P := affineExteriorPressurePosition scale c A
    let Ω := P '' (Metric.ball (0 : V) (2 * R))ᶜ
    Tendsto (fun ε : ℝ => (↑(scale⁻¹ ^ 3) : ℂ) *
      regularizedPeriodicStressGradientOn ε Ωᶜ (fun i j z => (S i j z : ℂ)) k (P x)) (𝓝[>] 0)
      (𝓝 ((↑(scale⁻¹ ^ 3) : ℂ) * (spatialGradient (fun z => p (z, t)) (exteriorPressureChart (P x)) k : ℂ) -
        (affineExteriorPressureGradientOfStress scale c A R S k x : ℂ))) := by
  intro S P Ω
  let D := euclideanPressureFrame A
  let N := ‖D.symm.toContinuousLinearMap‖
  let δ := R / (scale * (1 + N))
  have hden : 0 < scale * (1 + N) := mul_pos hs (by dsimp only [N]; positivity)
  have hδ : 0 < δ := div_pos hR hden
  have hU : MeasurableSet (Metric.ball (0 : V) (2 * R))ᶜ := Metric.isOpen_ball.measurableSet.compl
  obtain ⟨hΩ, _⟩ := measurableSet_image_affineExteriorPressurePosition hs c A hU
  have hsep (v : V) (hv : v ∈ Ω) : δ ≤ ‖P x - v‖ := by
    obtain ⟨y, hy, rfl⟩ := hv
    have hy₁ : 2 * R ≤ ‖y‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy
    have hxy : R ≤ ‖x - y‖ := by
      have h := norm_sub_norm_le y x
      rw [norm_sub_rev y x] at h
      linarith
    have hD : ‖x - y‖ ≤ N * ‖D (x - y)‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, D.symm_apply_apply] using
        D.symm.toContinuousLinearMap.le_opNorm (D (x - y))
    apply (div_le_iff₀ hden).mpr
    calc
      R ≤ N * ‖D (x - y)‖ := hxy.trans hD
      _ ≤ (1 + N) * ‖D (x - y)‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
      _ = ‖P x - P y‖ * (scale * (1 + N)) := by
        change _ = ‖affineExteriorPressurePosition scale c A x - affineExteriorPressurePosition scale c A y‖ *
          (scale * (1 + N))
        rw [affineExteriorPressurePosition_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
        field_simp [hs.ne']
        rfl
  have hucont := (smooth_space_slice hu.velocitySmooth ht).continuous
  have hS (i j : Fin 3) : Continuous (S i j) := ((continuous_apply j).comp hucont).mul
    ((continuous_apply i).comp hucont)
  have heq := affineExteriorPressureGradientOfStress_eq_newtonPeriodicStressGradientOn hs c A hA hR hS k hx
  have hlim := (hu.tendsto_regularizedPeriodicStressGradientOn_compl hν ht k hΩ hδ hsep).const_mul
    (↑(scale⁻¹ ^ 3) : ℂ)
  change Tendsto _ (𝓝[>] 0)
    (𝓝 ((↑(scale⁻¹ ^ 3) : ℂ) *
      ((spatialGradient (fun z => p (z, t)) (exteriorPressureChart (P x)) k : ℂ) -
        newtonPeriodicStressGradientOn Ω (fun i j z => (S i j z : ℂ)) k (P x)))) at hlim
  rw [mul_sub, ← heq] at hlim
  exact hlim

/-- The true exterior pressure contribution of a periodic solution has an
    affine-subtracted jet bound controlled by its initial cell energy. -/
theorem exists_affineExteriorPressureGradient_jet_bound_of_periodic_energy (i j k : Fin 3) :
    ∃ C ≥ (0 : ℝ), ∀ {T t ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure},
      SolvesOn (before T) ν u₀ u p → 0 ≤ ν → t ∈ Ico 0 T →
      ∀ {R : ℝ}, 1 ≤ R → ∀ (c : Space) (A : Space ≃L[ℝ] Space),
      LinearMap.det A.toLinearEquiv.toLinearMap = 1 → ∀ {L : ℝ}, ‖A.toContinuousLinearMap‖ ≤ L →
      ∀ x : V, ‖x‖ < R →
      let D := euclideanPressureFrame A
      let G := affineExteriorPressureGradient i j k (R ^ 2) c A R (fun z => u (z, t) j * u (z, t) i)
      let F (z : V) := G z - G 0 - fderiv ℝ G 0 z
      let B := C * ‖D.toContinuousLinearMap‖ ^ 2 * ‖D.symm.toContinuousLinearMap‖ ^ 6 *
        ((4 * L + 3) ^ 3 * cellEnergy c u₀ * R⁻¹ ^ 4 / 4)
      DifferentiableAt ℝ G x ∧ DifferentiableAt ℝ (fderiv ℝ G) x ∧
        ‖F x‖ ≤ B * ‖x‖ ^ 2 ∧ ‖fderiv ℝ F x‖ ≤ B * ‖x‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_affineExteriorPressureGradient_jet_bound i j k
  refine ⟨C, hC, ?_⟩
  intro T t ν u₀ u p hu hν ht R hR c A hA L hL x hx
  let S (z : Space) := u (z, t) j * u (z, t) i
  have hucont := (smooth_space_slice hu.velocitySmooth ht).continuous
  have hS : Continuous S := ((continuous_apply j).comp hucont).mul ((continuous_apply i).comp hucont)
  have hper : PeriodicScalar S := fun z l => congrArg (fun v : Space => v j * v i)
    (hu.velocityPeriodic (z, t) ((mem_before (z, t) T).mpr ht) l)
  have hE : cellIntegral c (fun z => ‖S z‖) ≤ cellEnergy c u₀ :=
    (cellIntegral_norm_stress_le_cellEnergy c hucont j i).trans (cellEnergy_le_initial hu hν ht c)
  exact hbound hR c A hA hL hS hper hE x hx

/-- The derivative of the exterior field is obtained by differentiating its kernel on the separated set. -/
theorem fderiv_affineExteriorPressureGradient (i j k : Fin 3) (scale : ℝ) (c : Space)
    (A : Space ≃L[ℝ] Space) {R : ℝ} (hR : 0 < R) {S : Space → ℝ} (hS : Continuous S)
    (hper : PeriodicScalar S) {x : V} (hx : ‖x‖ < R) :
    let D := euclideanPressureFrame A
    fderiv ℝ (affineExteriorPressureGradient i j k scale c A R S) x =
      ∫ y in (Metric.ball (0 : V) (2 * R))ᶜ, affinePressureStressPullback scale c A S y •
        ((fderiv ℝ (newtonPressureGradientKernel i j k) (D (x - y))).comp D.toContinuousLinearMap) := by
  intro D
  let K := newtonPressureGradientKernel i j k ∘ D
  let W := affinePressureStressPullback scale c A S
  obtain ⟨C, hC, hK⟩ := exists_newtonKernel_comp_frame_bounds i j k
  obtain ⟨M, hM, hWbound⟩ := exists_norm_le_affinePressureStressPullback scale c A hS hper
  have h := hasFDerivAt_exteriorStressConvolution (fun _ hz => contDiffAt_newtonKernel_comp_frame i j k D hz)
    (show 4 ≤ 4 by rfl) (show 0 ≤ C * ‖D.symm.toContinuousLinearMap‖ ^ 4 by positivity)
    (show 0 ≤ C * ‖D.toContinuousLinearMap‖ * ‖D.symm.toContinuousLinearMap‖ ^ 5 by positivity) hM
    (fun z hz => (hK D z hz).1) (fun z hz => (hK D z hz).2.1)
    hR (continuous_affinePressureStressPullback c A hS) hWbound hx
  change fderiv ℝ (exteriorStressConvolution K R W) x = _
  rw [h.fderiv]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with y hy
  change W y • fderiv ℝ K (x - y) = _
  rw [show K = newtonPressureGradientKernel i j k ∘ D from rfl,
    fderiv_newtonKernel_comp_frame i j k D (inverse_norm_sub_le_twice hR hx.le hy).1]

theorem measurable_fderiv_newtonPressureGradientKernel (i j k : Fin 3) :
    Measurable (fderiv ℝ (newtonPressureGradientKernel i j k)) := by
  classical
  let K := fderiv ℝ (newtonPressureGradientKernel i j k)
  let U : Set V := {0}ᶜ
  have hc : ContinuousOn K U := by
    intro z hz
    have hne : z ≠ 0 := by simpa only [U, mem_compl_iff, mem_singleton_iff] using hz
    exact ((contDiffAt_newtonPressureGradientKernel i j k hne).fderiv_right
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.continuousWithinAt
  have hMeas := hc.measurable_piecewise (g := fun _ : V => K 0)
    continuousOn_const (measurableSet_singleton (0 : V)).compl
  convert hMeas using 1
  funext z
  by_cases hz : z = 0
  · subst z
    simp [U, K]
  · exact (Set.piecewise_eq_of_mem U _ _ hz).symm

end NavierStokes
