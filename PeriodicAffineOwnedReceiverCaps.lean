import PeriodicAffineAdjointSpatialDivergence
import AffineEuclideanLerayOrthogonal
import AffineCutoff

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The Euclidean readout preserves the square integral and transfers an
    a.e. pointwise packet bound to the physical chart. -/
theorem integral_sq_chart_le_packetEnergy {f : Space → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (w : Packet) (B : ℝ)
    (h : ∀ᵐ y : V ∂volume, |f (chart y)| ≤ B * ‖w y‖) :
    (∫ y, |f y| ^ 2) ≤ B ^ 2 * ‖w‖ ^ 2 := by
  have hchart : MeasurePreserving (chart : V → Space) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hfi : Integrable (fun x => |f x| ^ 2) :=
    (hf.abs.pow 2).integrable_of_hasCompactSupport (hfc.comp_left (g := fun a : ℝ => |a| ^ 2) (by simp))
  have hi : Integrable (fun y : V => |f (chart y)| ^ 2) :=
    (hchart.integrable_comp_emb chart.toHomeomorph.measurableEmbedding).mpr hfi
  have hw : Integrable (fun y : V => ‖w y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding (fun x => |f x| ^ 2),
    ← integral_sq_norm_lp_eq w, ← integral_const_mul]
  refine integral_mono_ae hi (hw.const_mul _) ?_
  filter_upwards [h] with y hy
  simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hy 2

/-- A fixed cutoff derivative cap gives a pressure test norm fixed
    before the actual projected adjoint representative is chosen. -/
theorem sqrt_integral_sq_cutoffProjectedAdjoint_derivative_le
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D)
    (z : Packet) (Φ : V → C³) (hΦ : Continuous Φ)
    (hrep : Φ =ᵐ[volume] (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z : V → C³)) :
    let Ψ (x : Space) := complexPacketRealVelocity (Φ (chart.symm x))
    Real.sqrt (∫ x, |fderiv ℝ χ x (Ψ x)| ^ 2) ≤
      D * ‖complexPacketRealVelocity‖ * ‖z‖ := by
  intro Ψ
  let w := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z
  let f (x : Space) := fderiv ℝ χ x (Ψ x)
  have hΨ : Continuous Ψ := complexPacketRealVelocity.continuous.comp (hΦ.comp chart.symm.continuous)
  have hf : Continuous f := (hχ.continuous_fderiv one_ne_zero).clm_apply hΨ
  have hfc : HasCompactSupport f := hχc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => by
      by_contra hxχ
      exact hx (by simp [f, fderiv_of_notMem_tsupport ℝ hxχ])) (isClosed_tsupport _))
  have hpoint : ∀ᵐ y : V ∂volume, |f (chart y)| ≤ (D * ‖complexPacketRealVelocity‖) * ‖w y‖ := by
    filter_upwards [hrep] with y hy
    change |fderiv ℝ χ (chart y) (complexPacketRealVelocity (Φ (chart.symm (chart y))))| ≤ _
    rw [chart.symm_apply_apply, hy, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ χ (chart y)‖ * ‖complexPacketRealVelocity (w y)‖ :=
        (fderiv ℝ χ (chart y)).le_opNorm _
      _ ≤ D * (‖complexPacketRealVelocity‖ * ‖w y‖) :=
        mul_le_mul (hD _) (complexPacketRealVelocity.le_opNorm _) (norm_nonneg _) hD₀
      _ = _ := by ring
  have hbound := integral_sq_chart_le_packetEnergy hf hfc w (D * ‖complexPacketRealVelocity‖) hpoint
  have hw : ‖w‖ ≤ ‖z‖ := by
    simpa only [w, one_mul] using
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)).le_of_opNorm_le
        norm_affineEuclideanLeray_le_one z
  have hcap : 0 ≤ D * ‖complexPacketRealVelocity‖ := mul_nonneg hD₀ (norm_nonneg _)
  calc
    _ ≤ Real.sqrt ((D * ‖complexPacketRealVelocity‖) ^ 2 * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hbound
    _ = D * ‖complexPacketRealVelocity‖ * ‖w‖ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcap, Real.sqrt_sq (norm_nonneg w)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hw hcap

/-- The scaled cutoff has a uniform derivative cap with one inverse
    spatial radius. -/
theorem norm_fderiv_scaledCutoff_le {χ : Space → ℝ} (hχ : Differentiable ℝ χ)
    {D R : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hR : 0 < R) (x : Space) :
    ‖fderiv ℝ (scaledCutoff R χ) x‖ ≤ R⁻¹ * D := by
  apply (fderiv ℝ (scaledCutoff R χ) x).opNorm_le_bound (mul_nonneg (inv_nonneg.mpr hR.le) hD₀)
  intro v
  rw [fderiv_scaledCutoff_apply hχ R, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((fderiv ℝ χ (R⁻¹ • x)).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)))
    (inv_nonneg.mpr hR.le)

theorem hasCompactSupport_scaledCutoff {χ : Space → ℝ} (hc : HasCompactSupport χ)
    {R : ℝ} (hR : 0 < R) : HasCompactSupport (scaledCutoff R χ) := by
  have hK : IsCompact ((fun x : Space => R • x) '' tsupport χ) :=
    hc.image (continuous_const.smul continuous_id)
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  refine ⟨R⁻¹ • x, subset_tsupport χ (show χ (R⁻¹ • x) ≠ 0 from hx), ?_⟩
  change R • (R⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- One compact cutoff determines the pressure-test cap for every
    dilation and every actual projected adjoint test. -/
theorem exists_cutoffProjectedAdjoint_scaled_derivative_cap
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) :
    ∃ D ≥ (0 : ℝ), ∀ {R : ℝ}, 0 < R → ∀ (z : Packet) (Φ : V → C³), Continuous Φ →
      Φ =ᵐ[volume] (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z : V → C³) →
      let Ψ (x : Space) := complexPacketRealVelocity (Φ (chart.symm x))
      Real.sqrt (∫ x, |fderiv ℝ (scaledCutoff R χ) x (Ψ x)| ^ 2) ≤ (D / R) * ‖z‖ := by
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn (hχ.continuous_fderiv one_ne_zero).continuousOn
  let D₀ := max D 0
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hd (x : Space) : ‖fderiv ℝ χ x‖ ≤ D₀ := by
    by_cases hx : x ∈ tsupport χ
    · exact (hD x hx).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      exact hD₀
  refine ⟨D₀ * ‖complexPacketRealVelocity‖, by positivity, ?_⟩
  intro R hR z Φ hΦ hrep Ψ
  let L : Space →L[ℝ] Space := R⁻¹ • ContinuousLinearMap.id ℝ Space
  have hχR : ContDiff ℝ 1 (scaledCutoff R χ) := hχ.comp L.contDiff
  have hcR := hasCompactSupport_scaledCutoff hc hR
  have hbound := sqrt_integral_sq_cutoffProjectedAdjoint_derivative_le hχR hcR
    (mul_nonneg (inv_nonneg.mpr hR.le) hD₀)
    (norm_fderiv_scaledCutoff_le (hχ.differentiable one_ne_zero) hD₀ hd hR)
    z Φ hΦ hrep
  exact hbound.trans_eq (by simp only [div_eq_mul_inv]; ring)

end NavierStokes
