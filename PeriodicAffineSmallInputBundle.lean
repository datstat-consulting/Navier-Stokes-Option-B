import PeriodicAffineSmallInputSource

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 6500000 in
/-- Both possible low-input sides of the exact affine convection bundle
    have squared source norm smaller by the physical cutoff divided by
    the chart scale. -/
theorem exists_affineSelectedSmallInput_scaledGradient_bound
    {scale E D U M : ℝ} (hscale : 1 ≤ scale) (hM : 1 ≤ M) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hU : 0 ≤ U)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Set Space) (hK : IsCompact K) (hKm : MeasurableSet K) (hΨK : tsupport Ψ ⊆ K)
    (hgrad : ∀ y, ‖fderiv ℝ Ψ y‖ ≤ D * U)
    (S : Set WaveVector) (I : Finset (Fin 3 × Fin 3)) :
    let V := (volume K).toReal
    let C := (M / scale) * (720 * (2 * V + 1) * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 * V * D ^ 2)
    let kernel (j i : Fin 3) :=
      smallInputSourceKernel M (affineHighDerivativeKernel scale e center Ψ S j i)
    ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight (kernel j i)),
      let G : PhysicalPeriodicSource :=
        ∑ q ∈ I, periodicSourceTest zero_lt_one (kernel q.1 q.2) (hk q.1 q.2)
      scale ^ 2 * ‖G‖ ^ 2 ≤ (I.card : ℝ) ^ 2 * C * U ^ 2 := by
  classical
  intro V C kernel
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hscalePos : 0 < scale := zero_lt_one.trans_le hscale
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let energy := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  have henergy₀ : 0 ≤ energy := integral_nonneg fun _ => sq_nonneg _
  have hgradInt : energy ≤ V * (D * U) ^ 2 :=
    integral_sq_fderiv_le_support_volume hΨ hc K hK hKm hΨK (mul_nonneg hD hU) hgrad
  have hPsiInt : Integrable (fun y => ‖fderiv ℝ Ψ y‖ ^ 2) := by
    apply ((hΨ.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    exact (hc.fderiv ℝ).mono' (fun y hy => by
      by_contra hn
      exact hy (by simp [image_eq_zero_of_notMem_tsupport hn]))
  have hsingle (j i : Fin 3) := exists_affineHighDerivativeKernel_smallInput_bound hscale hM e hdet
    center corner hΨ hcore S j i
  choose hk hbound using hsingle
  refine ⟨hk, ?_⟩
  let G (q : Fin 3 × Fin 3) : PhysicalPeriodicSource :=
    periodicSourceTest zero_lt_one (kernel q.1 q.2) (hk q.1 q.2)
  have hpoint (q : Fin 3 × Fin 3) (_ : q ∈ I) : scale ^ 2 * ‖G q‖ ^ 2 ≤ C * U ^ 2 := by
    let F := affineHighDerivativeProfile scale e Ψ q.1 q.2
    let B := 3 * ‖scale⁻¹ • e.symm (basis q.1)‖ *
      ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis q.2)‖
    let Q := (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2
    have hframe : scale ^ 4 * B ^ 2 ≤ Q :=
      affineHighDerivative_frame_factor_le hscale hE e he hei q.1 q.2
    have hFsupp : tsupport F ⊆ tsupport Ψ :=
      tsupport_affineHighDerivativeProfile_subset scale e Ψ q.1 q.2
    have hF : Continuous F := continuous_affineHighDerivativeProfile scale e hΨ q.1 q.2
    have hFint : Integrable (fun y => ‖F y‖ ^ 2) := by
      have hcF : HasCompactSupport F := hc.of_isClosed_subset (isClosed_tsupport F) hFsupp
      apply (hF.norm.pow 2).integrable_of_hasCompactSupport
      exact hcF.mono' (fun y hy => by
        by_contra hn
        have hz : F y = 0 := image_eq_zero_of_notMem_tsupport hn
        exact hy (by change ‖F y‖ ^ 2 = 0; simp [hz]))
    have hL1 : (∫ y, ‖F y‖) ^ 2 ≤ V * ∫ y, ‖F y‖ ^ 2 :=
      sq_integral_norm_le_support_volume_mul_integral_sq hF hK hKm (hFsupp.trans hΨK)
    have hL2 : (∫ y, ‖F y‖ ^ 2) ≤ B ^ 2 * energy := by
      dsimp only [energy]
      rw [← integral_const_mul]
      apply integral_mono hFint (hPsiInt.const_mul _)
      intro y
      have h := norm_affineHighDerivativeProfile_le scale e Ψ q.1 q.2 y
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by change (B * _) ^ 2 = _; ring)
    have hProfile : 2 * (∫ y, ‖F y‖) ^ 2 + ∫ y, ‖F y‖ ^ 2 ≤ (2 * V + 1) * (B ^ 2 * energy) := by
      calc
        _ ≤ (2 * V + 1) * ∫ y, ‖F y‖ ^ 2 := by linarith only [hL1]
        _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by positivity)
    calc
      _ ≤ scale ^ 2 * ((720 * M * scale) * (2 * (∫ y, ‖F y‖) ^ 2 + ∫ y, ‖F y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbound q.1 q.2) (sq_nonneg _)
      _ ≤ scale ^ 2 * ((720 * M * scale) * ((2 * V + 1) * (B ^ 2 * energy))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProfile (by positivity)) (sq_nonneg _)
      _ = ((M / scale) * (720 * (2 * V + 1))) * (scale ^ 4 * B ^ 2) * energy := by
        field_simp [hscalePos.ne']
        <;> ring
      _ ≤ ((M / scale) * (720 * (2 * V + 1))) * Q * energy :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hframe (by positivity)) henergy₀
      _ ≤ ((M / scale) * (720 * (2 * V + 1))) * Q * (V * (D * U) ^ 2) :=
        mul_le_mul_of_nonneg_left hgradInt (by positivity)
      _ = C * U ^ 2 := by dsimp only [C, Q]; ring
  exact scaled_norm_finite_bundle_sq_le I G (zero_le_one.trans hscale) hC hU hpoint

#print axioms exists_affineSelectedSmallInput_scaledGradient_bound

end NavierStokes
