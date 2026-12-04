import PeriodicAffineHighReceiver
import PeriodicAffineFourierSampling

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace NavierStokes

private theorem star_unitCellFourierCoeff_real {f : Space → ℝ}
    (hf : Continuous f) (corner : Space) (k : WaveVector) :
    star (unitCellFourierCoeff corner (fun x => (f x : ℂ)) (-k)) =
      unitCellFourierCoeff corner (fun x => (f x : ℂ)) k := by
  let cell : Set Space := {x | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}
  have hf' : Continuous (fun x => modeCharacter k x * (f x : ℂ)) :=
    (smooth_modeCharacter k).continuous.mul (Complex.continuous_ofReal.comp hf)
  have hc : IntegrableOn (fun x => modeCharacter k x * (f x : ℂ)) (periodicCell corner) :=
    hf'.continuousOn.integrableOn_compact isCompact_Icc
  have hI : IntegrableOn (fun x => modeCharacter k x * (f x : ℂ)) cell :=
    hc.mono_set (show cell ⊆ periodicCell corner from
      fun _ hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩)
  unfold unitCellFourierCoeff
  rw [neg_neg]
  change Complex.conjCLE.toContinuousLinearMap (∫ x in cell, modeCharacter k x * (f x : ℂ)) =
    ∫ x in cell, modeCharacter (-k) x * (f x : ℂ)
  rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hI]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change conj (modeCharacter k x * (f x : ℂ)) = modeCharacter (-k) x * (f x : ℂ)
  rw [map_mul, Complex.conj_ofReal, modeCharacter_neg]

set_option maxHeartbeats 2200000 in
/-- The sampled output receiver is the physical Fourier coefficient of
    the test pushed forward by the frame on its containing unit cell. -/
theorem affineHighOutputReceiver_eq_unitCellFourierCoeff
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : Continuous Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (k : WaveVector) (i : Fin 3) :
    affineHighOutputReceiver scale e center Ψ k i =
      unitCellFourierCoeff corner
        (fun x => (e (Ψ (scale • e.symm (x - center))) i : ℂ)) k := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let L := Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp B)
  let F (y : Space) := L (Ψ y)
  have hF : Continuous F := L.continuous.comp hΨ
  have hsF : tsupport F ⊆ tsupport Ψ := by
    apply closure_mono
    intro x hx hz
    exact hx (show L (Ψ x) = 0 by rw [hz, map_zero])
  let G (x : Space) := e (Ψ (scale • e.symm (x - center))) i
  have hG : Continuous G := (continuous_apply i).comp (e.continuous.comp
    (hΨ.comp (continuous_const.smul (e.symm.continuous.comp (continuous_id.sub continuous_const)))))
  have hcoeff : unitCellFourierCoeff corner (fun x => F (scale • e.symm (x - center))) (-k) =
      (↑scale⁻¹ : ℂ) * unitCellFourierCoeff corner (fun x => (G x : ℂ)) (-k) := by
    let cell : Set Space := {x | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}
    unfold unitCellFourierCoeff
    calc
      _ = ∫ x in cell, (↑scale⁻¹ : ℂ) * (modeCharacter (-(-k)) x * (G x : ℂ)) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change modeCharacter (-(-k)) x * ((scale⁻¹ * G x : ℝ) : ℂ) =
            (↑scale⁻¹ : ℂ) * (modeCharacter (-(-k)) x * (G x : ℂ))
          push_cast
          ring
      _ = _ := integral_const_mul _ _
  change star ((↑(scale⁻¹ ^ 2) : ℂ) * affineScalarFourierTest B center F k) =
    unitCellFourierCoeff corner (fun x => (G x : ℂ)) k
  rw [affineScalarFourierTest_eq_unitCellFourierCoeff hscale e hdet center corner hF (hsF.trans hcore),
    hcoeff]
  have hs : (↑(scale⁻¹ ^ 2) : ℂ) * ((↑(scale ^ 3) : ℂ) * (↑scale⁻¹ : ℂ)) = 1 := by
    push_cast
    have hne : (↑scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale.ne'
    field_simp
  rw [← mul_assoc (↑(scale ^ 3) : ℂ), ← mul_assoc, hs, one_mul,
    star_unitCellFourierCoeff_real hG]

set_option maxHeartbeats 1900000 in
/-- The actual receiver loses exactly the chart volume factor in the
    square-summed physical Fourier bound. -/
theorem sum_sq_norm_affineHighOutputReceiver_apply_le
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : Continuous Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (E : Finset WaveVector) (i : Fin 3) :
    (∑ q ∈ E, ‖affineHighOutputReceiver scale e center Ψ q i‖ ^ 2) ≤
      scale⁻¹ ^ 3 * ∫ y, |e (Ψ y) i| ^ 2 := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let L := Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp B)
  let F (y : Space) := L (Ψ y)
  have hF : Continuous F := L.continuous.comp hΨ
  have hsF : tsupport F ⊆ tsupport Ψ := by
    apply closure_mono
    intro x hx hz
    exact hx (show L (Ψ x) = 0 by rw [hz, map_zero])
  have hsample := sum_sq_affineScalarFourierTest_le hscale e hdet center corner hF
    (hsF.trans hcore) E
  have hFNorm (y : Space) : ‖F y‖ ^ 2 = scale⁻¹ ^ 2 * |e (Ψ y) i| ^ 2 := by
    change ‖((scale⁻¹ * e (Ψ y) i : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hscale.le), mul_pow]
  have hpower : scale⁻¹ ^ 4 * (scale ^ 3 * scale⁻¹ ^ 2) = scale⁻¹ ^ 3 := by
    field_simp [hscale.ne']
  calc
    _ = scale⁻¹ ^ 4 * ∑ q ∈ E, ‖affineScalarFourierTest B center F q‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      change ‖star ((↑(scale⁻¹ ^ 2) : ℂ) * affineScalarFourierTest B center F q)‖ ^ 2 = _
      rw [norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      ring
    _ ≤ scale⁻¹ ^ 4 * (scale ^ 3 * ∫ y, ‖F y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsample (by positivity)
    _ = _ := by
      simp_rw [hFNorm]
      rw [integral_const_mul, ← mul_assoc (scale ^ 3), ← mul_assoc, hpower]

end NavierStokes
