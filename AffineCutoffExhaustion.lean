import AffineCutoffEnergyBalance
import AffineEnergyResidual
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Exhaustion of the affine cutoff energy balances

The boundary work at radius (R) is bounded by (R^{-1}) times the
spacetime flux budget. The cutoff weights tend to one in the endpoint
energies and exhaust the nonnegative dissipation.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

/-- The coordinate space admits a smooth compactly supported cutoff that is
    one on its unit ball and has bounded derivative. -/
theorem exists_affine_energy_cutoff :
    ∃ (χ : Space → ℝ) (D : ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ 0 ≤ D ∧
      (∀ x, |χ x| ≤ 1) ∧ (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧ (∀ x, ‖fderiv ℝ χ x‖ ≤ D) := by
  let E := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let L := E.toContinuousLinearMap
  let r := max 1 ‖L‖
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨r, r + 1, zero_lt_one.trans_le (le_max_left _ _), lt_add_of_pos_right _ zero_lt_one⟩
  let χ : Space → ℝ := bump ∘ L
  have hχ : ContDiff ℝ ∞ χ := bump.contDiff.comp L.contDiff
  have hχc : HasCompactSupport χ := bump.hasCompactSupport.comp_homeomorph E.toHomeomorph
  have hgradc : IsCompact (tsupport (fderiv ℝ χ)) := hχc.fderiv ℝ
  obtain ⟨D, hbound⟩ := hgradc.exists_bound_of_continuousOn
    (hχ.continuous_fderiv (by simp)).continuousOn
  refine ⟨χ, max 0 D, hχ, hχc, le_max_left _ _, ?_, ?_, ?_⟩
  · intro x
    exact (abs_of_nonneg bump.nonneg).trans_le bump.le_one
  · intro x hx
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (L.le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans (le_max_right _ _))
  · intro x
    by_cases hx : x ∈ tsupport (fderiv ℝ χ)
    · exact (hbound x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_left _ _

/-- The cutoff equals one on the ball whose radius is the scaling radius. -/
theorem scaledCutoff_eq_one_of_norm_le {χ : Space → ℝ}
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≤ R) :
    scaledCutoff R χ x = 1 := by
  apply hχone
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
  exact (div_le_one hR).mpr hx

private abbrev cutoffRadius (n : ℕ) : ℝ := (↑(n + 1) : ℝ)

private theorem cutoffRadius_pos (n : ℕ) : 0 < cutoffRadius n := by
  dsimp only [cutoffRadius]
  exact_mod_cast Nat.succ_pos n

private theorem tendsto_cutoffRadius : Tendsto cutoffRadius atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

private theorem tendsto_cutoff_endpoint {χ : Space → ℝ} (hχ : Continuous χ)
    (hχb : ∀ x, |χ x| ≤ 1) (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {f : Space → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n => ∫ x, scaledCutoff (cutoffRadius n) χ x ^ 2 * f x) atTop (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · intro n
    have hcut : Continuous (scaledCutoff (cutoffRadius n) χ) :=
      hχ.comp (continuous_const.smul continuous_id)
    exact ((hcut.pow 2).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    have h : |scaledCutoff (cutoffRadius n) χ x| ≤ 1 := hχb _
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr h
  · refine Eventually.of_forall fun x => ?_
    have heq : (fun n => scaledCutoff (cutoffRadius n) χ x ^ 2 * f x) =ᶠ[atTop] fun _ => f x := by
      filter_upwards [(tendsto_atTop.mp tendsto_cutoffRadius) ‖x‖] with n hn
      rw [scaledCutoff_eq_one_of_norm_le hχone (cutoffRadius_pos n) hn, one_pow, one_mul]
    exact tendsto_const_nhds.congr' heq.symm

/-- A flux bound on the full time strip supplies the boundary budget in
    the fixed-cutoff weak-gradient limit. -/
theorem affineCutoffBoundaryWork_interval_le_of_flux_budget {a b ν γ : ℝ} (hab : a ≤ b)
    {χ : Space → ℝ} (hχ : Differentiable ℝ χ) (hχb : ∀ x, |χ x| ≤ 1)
    {D R B : ℝ} (hD : 0 ≤ D) (hR : 0 < R) (hgrad : ∀ x, ‖fderiv ℝ χ x‖ ≤ D)
    {F : ℝ → Space ≃L[ℝ] Space} {W v : Velocity} {p : Pressure}
    (hmeas : AEStronglyMeasurable (affineCutoffBoundaryWork (scaledCutoff R χ) F W v p ν γ)
      (volume.prod (volume.restrict (Ioc a b))))
    (hflux : Integrable (affineBoundaryFluxMagnitude F W v p ν γ)
      (volume.prod (volume.restrict (Ioc a b))))
    (hbudget : (∫ z, affineBoundaryFluxMagnitude F W v p ν γ z
      ∂(volume.prod (volume.restrict (Ioc a b)))) ≤ B) :
    |∫ t in a..b, ∫ x, affineCutoffBoundaryWork (scaledCutoff R χ) F W v p ν γ (x, t)| ≤
      (2 * (R⁻¹ * D)) * B := by
  obtain ⟨hi, h⟩ := integrable_and_abs_integral_affineCutoffBoundaryWork_le hχ hχb hR hgrad hmeas hflux
  rw [integral_prod_symm _ hi, ← intervalIntegral.integral_of_le hab] at h
  exact h.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))

/-- Cutoff balances with inverse-radius boundary budgets imply the full
    kinetic energy inequality and integrability of the dissipation. -/
theorem integrable_and_affine_energy_balance_of_scaledCutoff_exhaustion {μ : Measure Spacetime}
    {χ initial terminal : Space → ℝ} {d : Spacetime → ℝ} {ν D B : ℝ}
    (hν : 0 < ν) (hχ : Continuous χ) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (h₀ : Integrable initial volume) (h₁ : Integrable terminal volume)
    (hd : Measurable d) (hnonneg : ∀ z, 0 ≤ d z)
    (hint : ∀ n : ℕ, Integrable (fun z => scaledCutoff (↑(n + 1) : ℝ) χ z.1 ^ 2 * d z) μ)
    (hbalance : ∀ n : ℕ, (∫ x, scaledCutoff (↑(n + 1) : ℝ) χ x ^ 2 * terminal x) +
        ν * (∫ z, scaledCutoff (↑(n + 1) : ℝ) χ z.1 ^ 2 * d z ∂μ) ≤
      (∫ x, scaledCutoff (↑(n + 1) : ℝ) χ x ^ 2 * initial x) + (2 * ((↑(n + 1) : ℝ)⁻¹ * D)) * B) :
    Integrable d μ ∧ (∫ x, terminal x) + ν * (∫ z, d z ∂μ) ≤ ∫ x, initial x := by
  let U (n : ℕ) : Set Spacetime := Metric.closedBall (0 : Space) (cutoffRadius n) ×ˢ univ
  have hU : Monotone U := by
    intro m n hmn
    exact prod_mono_left (Metric.closedBall_subset_closedBall (by
      change (↑(m + 1) : ℝ) ≤ (↑(n + 1) : ℝ)
      exact_mod_cast Nat.add_le_add_right hmn 1))
  have hcover : ⋃ n, U n = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z.1‖
    have hball : z.1 ∈ Metric.closedBall (0 : Space) (cutoffRadius n) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hn.trans (by exact_mod_cast Nat.le_succ n)
    exact mem_iUnion.mpr ⟨n, hball, mem_univ _⟩
  have hzone (n : ℕ) (z : Spacetime) (hz : z ∈ U n) : scaledCutoff (cutoffRadius n) χ z.1 = 1 := by
    have hball : z.1 ∈ Metric.closedBall (0 : Space) (cutoffRadius n) := hz.1
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    exact scaledCutoff_eq_one_of_norm_le hχone (cutoffRadius_pos n) hball
  have hinv := tendsto_inv_atTop_zero.comp tendsto_cutoffRadius
  have hbd : Tendsto (fun n => (2 * ((cutoffRadius n)⁻¹ * D)) * B) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using ((hinv.mul_const D).const_mul (2 : ℝ)).mul_const B
  exact integrable_and_energy_balance_of_cutoff_exhaustion (U := U) hν
    (fun _ => Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ) hU hcover hzone hd hnonneg hint
    (tendsto_cutoff_endpoint hχ hχb hχone h₀) (tendsto_cutoff_endpoint hχ hχb hχone h₁) hbd hbalance

private theorem integral_metricSnapshot_eq_weighted {χ : Space → ℝ} {u : Space → Space}
    {e : Space ≃L[ℝ] Space}
    {w : Lp (EuclideanSpace ℝ (Fin 3)) 2 ((volume : Measure Space).restrict (tsupport χ))}
    (hw : ∀ᵐ x ∂(volume : Measure Space).restrict (tsupport χ),
      EuclideanSpace.equiv (Fin 3) ℝ (w x) = χ x • u x) :
    (∫ x in tsupport χ, affineOneFormEnergy e (EuclideanSpace.equiv (Fin 3) ℝ (w x))) =
      ∫ x, χ x ^ 2 * affineOneFormEnergy e (u x) := by
  have hzero (x : Space) (hx : x ∉ tsupport χ) : χ x ^ 2 * affineOneFormEnergy e (u x) = 0 := by
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx]
  simp only [affineOneFormEnergy, map_smul, squaredSpeed, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

set_option maxHeartbeats 600000 in
private theorem integrable_and_integral_metricGradient_eq_weighted {χ : Space → ℝ} {a b : ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {g : Spacetime → SpatialGradientTensor}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hG : ∀ᵐ z ∂affineCutoffCylinderMeasure χ a b, G z = χ z.1 • g z)
    (hi : Integrable (fun z => ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (G z)‖ ^ 2)
      (affineCutoffCylinderMeasure χ a b)) :
    let μ := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc a b))
    let d (z : Spacetime) := χ z.1 ^ 2 * ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2
    Integrable d μ ∧
      (∫ z, ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (G z)‖ ^ 2
        ∂affineCutoffCylinderMeasure χ a b) = ∫ z, d z ∂μ := by
  intro μ d
  let S := tsupport χ ×ˢ (univ : Set ℝ)
  let dG (z : Spacetime) := ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (G z)‖ ^ 2
  have hK : IsClosed (tsupport χ) := isClosed_closure
  have hS : MeasurableSet S := hK.measurableSet.prod MeasurableSet.univ
  have hμ : affineCutoffCylinderMeasure χ a b = μ.restrict S := by
    have heq := Measure.prod_restrict (μ := (volume : Measure Space))
      (ν := (volume : Measure ℝ).restrict (Ioc a b)) (s := tsupport χ) (t := (univ : Set ℝ))
    simpa only [Measure.restrict_univ, affineCutoffCylinderMeasure, μ, S] using heq
  have heq : dG =ᵐ[affineCutoffCylinderMeasure χ a b] d := by
    filter_upwards [hG] with z hz
    dsimp only [dG, d]
    rw [hz, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hcut : IntegrableOn d S μ := by
    change Integrable d (μ.restrict S)
    rw [← hμ]
    exact hi.congr heq
  have hzero (z : Spacetime) (hz : z ∉ S) : d z = 0 := by
    have hx : z.1 ∉ tsupport χ := fun hx => hz ⟨hx, mem_univ _⟩
    simp [d, image_eq_zero_of_notMem_tsupport hx]
  have hindicator : S.indicator d = d := by
    funext z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hzero z hz]
  have hfull := (integrable_indicator_iff hS).2 hcut
  rw [hindicator] at hfull
  refine ⟨hfull, (integral_congr_ae heq).trans ?_⟩
  rw [hμ]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero

set_option maxHeartbeats 650000 in
/-- Coherent limits of the fixed-cutoff energy inequalities give the full
    strip inequality. Each limiting trace and gradient represents the
    corresponding cutoff of a common physical field. -/
theorem integrable_and_affine_energy_balance_of_scaledCutoff_limits
    {χ : Space → ℝ} {a b ν D B : ℝ} {W₀ W₁ : Space → Space} {g : Spacetime → SpatialGradientTensor}
    {F : ℝ → Space ≃L[ℝ] Space}
    {w₀ w₁ : ∀ n : ℕ, Lp (EuclideanSpace ℝ (Fin 3)) 2
      ((volume : Measure Space).restrict (tsupport (scaledCutoff (cutoffRadius n) χ)))}
    {G : ∀ n : ℕ, Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure (scaledCutoff (cutoffRadius n) χ) a b)}
    (hν : 0 < ν) (hχ : Continuous χ) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1) :
    let μ := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc a b))
    let initial (x : Space) := affineOneFormEnergy (F a) (W₀ x)
    let terminal (x : Space) := affineOneFormEnergy (F b) (W₁ x)
    let d (z : Spacetime) := ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2
    Integrable initial volume → Integrable terminal volume → Measurable d →
    (∀ n, ∀ᵐ x ∂(volume : Measure Space).restrict (tsupport (scaledCutoff (cutoffRadius n) χ)),
      EuclideanSpace.equiv (Fin 3) ℝ (w₀ n x) = scaledCutoff (cutoffRadius n) χ x • W₀ x) →
    (∀ n, ∀ᵐ x ∂(volume : Measure Space).restrict (tsupport (scaledCutoff (cutoffRadius n) χ)),
      EuclideanSpace.equiv (Fin 3) ℝ (w₁ n x) = scaledCutoff (cutoffRadius n) χ x • W₁ x) →
    (∀ n, ∀ᵐ z ∂affineCutoffCylinderMeasure (scaledCutoff (cutoffRadius n) χ) a b,
      G n z = scaledCutoff (cutoffRadius n) χ z.1 • g z) →
    (∀ n,
      let ψ := scaledCutoff (cutoffRadius n) χ
      let dG (z : Spacetime) := ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (G n z)‖ ^ 2
      Integrable dG (affineCutoffCylinderMeasure ψ a b) ∧
        (∫ x in tsupport ψ, affineOneFormEnergy (F b) (EuclideanSpace.equiv (Fin 3) ℝ (w₁ n x))) +
          ν * (∫ z, dG z ∂affineCutoffCylinderMeasure ψ a b) ≤
        (∫ x in tsupport ψ, affineOneFormEnergy (F a) (EuclideanSpace.equiv (Fin 3) ℝ (w₀ n x))) +
          (2 * ((cutoffRadius n)⁻¹ * D)) * B) →
    Integrable d μ ∧ (∫ x, terminal x) + ν * (∫ z, d z ∂μ) ≤ ∫ x, initial x := by
  intro μ initial terminal d h₀ h₁ hd hw₀ hw₁ hg hlocal
  have hdCut (n : ℕ) := integrable_and_integral_metricGradient_eq_weighted (F := F) (hg n) (hlocal n).1
  apply integrable_and_affine_energy_balance_of_scaledCutoff_exhaustion hν hχ hχb hχone h₀ h₁ hd
    (fun _ => sq_nonneg _) (fun n => (hdCut n).1)
  intro n
  have hn := (hlocal n).2
  rw [integral_metricSnapshot_eq_weighted (hw₀ n), integral_metricSnapshot_eq_weighted (hw₁ n), (hdCut n).2] at hn
  exact hn

end NavierStokes
