import PeriodicAffineLatticeSourceEstimate
import AffineCompactTestDerivativeZero

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- One chart derivative profile from the high-convection transposition. -/
noncomputable def affineHighDerivativeProfile (scale : ℝ) (e : Space ≃L[ℝ] Space)
    (Ψ : Space → Space) (j i : Fin 3) (y : Space) : ℂ :=
  (dotVelocity (fderiv ℝ Ψ y (scale⁻¹ • e.symm (basis j)))
    (spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)) : ℂ)

/-- One component of the selected high-advector kernel, with both input
    frequency sets unrestricted. -/
noncomputable def affineHighDerivativeKernel (scale : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (S : Set WaveVector) (j i : Fin 3) :
    PeriodicSourceIndex → ℂ :=
  {z : PeriodicSourceIndex | z.1.1 ∈ S ∧ z.1.2 = j ∧ z.2.2 = i}.indicator
    (fun z => affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
      (affineHighDerivativeProfile scale e Ψ j i) (z.1.1 + z.2.1))

theorem continuous_affineHighDerivativeProfile
    (scale : ℝ) (e : Space ≃L[ℝ] Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ)
    (j i : Fin 3) : Continuous (affineHighDerivativeProfile scale e Ψ j i) := by
  unfold affineHighDerivativeProfile
  exact Complex.continuous_ofReal.comp (continuous_dotVelocity
    ((hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const) continuous_const)

theorem tsupport_affineHighDerivativeProfile_subset
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (Ψ : Space → Space) (j i : Fin 3) :
    tsupport (affineHighDerivativeProfile scale e Ψ j i) ⊆ tsupport Ψ := by
  apply closure_minimal _ (isClosed_tsupport Ψ)
  intro y hy
  by_contra h
  have hz : fderiv ℝ Ψ y = 0 := fderiv_of_notMem_tsupport ℝ h
  apply hy
  simp [affineHighDerivativeProfile, hz, dotVelocity]

theorem affineHighDerivativeProfile_zero_output
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) (j i : Fin 3) :
    affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
      (affineHighDerivativeProfile scale e Ψ j i) 0 = 0 := by
  let v := scale⁻¹ • e.symm (basis j)
  let w := spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)
  have hD : Continuous (fun y => fderiv ℝ Ψ y v) :=
    (hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI : Integrable (fun y => dotVelocity (fderiv ℝ Ψ y v) w) :=
    integrable_dotVelocity_of_hasCompactSupport_left hD continuous_const (hc.fderiv_apply ℝ v)
  have hz := integral_dotVelocity_fderiv_compact_constant_eq_zero hΨ hc v w
  have hcomplex := Complex.ofRealCLM.integral_comp_comm hI
  have hchar (y : Space) : modeCharacter 0 ((scale⁻¹ • e.toContinuousLinearMap) y + center) = 1 := by
    simp [modeCharacter, modePhase_apply]
  unfold affineScalarFourierTest
  simp_rw [hchar, mul_one]
  change (∫ y, (dotVelocity (fderiv ℝ Ψ y v) w : ℂ)) = 0
  change (∫ y, Complex.ofRealCLM (dotVelocity (fderiv ℝ Ψ y v) w)) = 0
  rw [hcomplex, hz]
  rfl

/-- Each selected high-convection component has a source bound in terms
    of its chart derivative profile, with a constant independent of the selector. -/
theorem exists_affineHighDerivativeKernel_source_bound
    {scale σ : ℝ} (hscale : 1 ≤ scale) (hσ : 0 < σ) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (S : Set WaveVector) (j i : Fin 3) :
    let F := affineHighDerivativeProfile scale e Ψ j i
    let H := affineHighDerivativeKernel scale e center Ψ S j i
    ∃ hkernel : Summable (periodicSourceKernelWeight H),
      ‖periodicSourceTest hσ H hkernel‖ ^ 2 ≤
        360 * σ ^ 2 * (2 * scale ^ 2 * (∫ y, ‖F y‖) ^ 2 + scale ^ 2 * ∫ y, ‖F y‖ ^ 2) := by
  classical
  intro F H
  have hF : Continuous F := continuous_affineHighDerivativeProfile scale e hΨ j i
  have hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} :=
    (tsupport_affineHighDerivativeProfile_subset scale e Ψ j i).trans hcore
  have hzero : affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F 0 = 0 :=
    affineHighDerivativeProfile_zero_output scale e center hΨ hc j i
  have hH (z : PeriodicSourceIndex) : let k := z.1.1 + z.2.1
      ‖H z‖ ≤ 1 * frequencyMagnitude k *
        (‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ / frequencyMagnitude k) := by
    intro k
    by_cases hz : z.1.1 ∈ S ∧ z.1.2 = j ∧ z.2.2 = i
    · have hHz : H z = affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k := by
        simp [H, affineHighDerivativeKernel, hz, F, k]
      rw [hHz]
      by_cases hk : frequencyMagnitude k = 0
      · have hk0 : k = 0 := by
          by_contra hk0
          have hp : 0 < frequencyMagnitude k := mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos hk0))
          exact (ne_of_gt hp) hk
        simp [hk0, hzero, hk]
      · have hratio : frequencyMagnitude k *
            (‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ / frequencyMagnitude k) =
            ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ := by
          field_simp
        simpa only [one_mul, hratio] using
          (le_refl ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖)
    · have hHz : H z = 0 := by simp [H, affineHighDerivativeKernel, hz]
      rw [hHz, norm_zero, one_mul]
      exact mul_nonneg (frequencyMagnitude_nonneg k)
        (div_nonneg (norm_nonneg _) (frequencyMagnitude_nonneg k))
  obtain ⟨hkernel, hbound⟩ := exists_affineSampled_periodicSourceTest_bound hscale hσ e hdet
    center corner hF hsupport H 1 hH
  exact ⟨hkernel, by simpa only [one_pow, mul_one] using hbound⟩

end NavierStokes
