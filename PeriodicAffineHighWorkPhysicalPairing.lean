import PeriodicAffineHighComponentPhysicalPairing
import PeriodicAffineBilinearCoordinates
import AffineTransportWork

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The compact affine high-convection work is the real part of the
    finite bundle of unrestricted physical source tests. -/
theorem SolvesOn.integral_affineHighWork_eq_sourceBundle
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hk : ∀ j i, Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel scale e center Ψ {n | M < frequencyMagnitude n} j i))) :
    let B := scale⁻¹ • e.toContinuousLinearMap
    let w (x : Space) := u (x, t)
    let high (x : Space) := w x - periodicLowFrequencyVelocity M w x
    let H (q : Fin 3 × Fin 3) := affineHighDerivativeKernel scale e center Ψ {n | M < frequencyMagnitude n} q.1 q.2
    (∫ y, dotVelocity (fderiv ℝ Ψ y (scale⁻¹ • e.symm (high (B y + center))))
      (spatialTranspose B (w (B y + center)))) =
      (⟪∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one (H q) (hk q.1 q.2),
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re := by
  classical
  intro B w high H
  let V (y : Space) := scale⁻¹ • e.symm (high (B y + center))
  let W (y : Space) := spatialTranspose B (w (B y + center))
  let R (y : Space) := dotVelocity (fderiv ℝ Ψ y (V y)) (W y)
  let P := normalizedFourierSourceAt hu zero_lt_one 0 t
  let C (j i : Fin 3) (y : Space) : ℂ := affineHighDerivativeProfile scale e Ψ j i y *
    (((w (B y + center) j - periodicLowFrequencyVelocity M w (B y + center) j : ℝ) : ℂ) *
      (w (B y + center) i : ℂ))
  have hw : Continuous w := (hu.smoothPeriodicSolenoidal_slice ht).1.continuous
  have hlow : Continuous (periodicLowFrequencyVelocity M w) := (smooth_periodicLowFrequencyVelocity M w).continuous
  have hpos : Continuous (fun y : Space => B y + center) := B.continuous.add continuous_const
  have hV : Continuous V := (e.symm.continuous.comp ((hw.sub hlow).comp hpos)).const_smul _
  have hW : Continuous W := (spatialTranspose B).continuous.comp (hw.comp hpos)
  have hD : Continuous (fun y => fderiv ℝ Ψ y (V y)) :=
    (hΨ.continuous_fderiv one_ne_zero).clm_apply hV
  have hDc : HasCompactSupport (fun y => fderiv ℝ Ψ y (V y)) := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport Ψ)
    intro y hy
    by_contra hout
    exact hy (by simp [fderiv_of_notMem_tsupport ℝ hout])
  have hR : Integrable R := integrable_dotVelocity_of_hasCompactSupport_left hD hW hDc
  have hcast : Integrable (fun y => (R y : ℂ)) := Complex.ofRealCLM.integrable_comp hR
  have hC (j i : Fin 3) : Integrable (C j i) := by
    have hF := continuous_affineHighDerivativeProfile scale e hΨ j i
    have hFc : HasCompactSupport (affineHighDerivativeProfile scale e Ψ j i) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_affineHighDerivativeProfile_subset scale e Ψ j i)
    have hcont : Continuous (C j i) := hF.mul
      ((Complex.continuous_ofReal.comp ((continuous_apply j).comp ((hw.sub hlow).comp hpos))).mul
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp (hw.comp hpos))))
    apply hcont.integrable_of_hasCompactSupport
    apply hFc.of_isClosed_subset (isClosed_tsupport _)
    exact closure_mono fun y hy hz => hy (by simp [C, hz])
  have hpoint (y : Space) : (R y : ℂ) = ∑ j : Fin 3, ∑ i : Fin 3, C j i y := by
    let A := (fderiv ℝ Ψ y).comp (scale⁻¹ • e.symm.toContinuousLinearMap)
    let D := spatialTranspose B
    have hcoord := complex_dotVelocity_linearMaps A D (high (B y + center)) (w (B y + center))
    change (dotVelocity (A (high (B y + center))) (D (w (B y + center))) : ℂ) = _
    rw [hcoord]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    simp only [C, A, D, B, high, affineHighDerivativeProfile, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, Pi.sub_apply]
    ring
  have hphysical : (∫ y, (R y : ℂ)) = ∑ j : Fin 3, ∑ i : Fin 3, ⟪periodicSourceTest zero_lt_one
      (H (j, i)) (hk j i), P⟫_ℂ := by
    calc
      _ = ∫ y, ∑ j : Fin 3, ∑ i : Fin 3, C j i y :=
        integral_congr_ae (Eventually.of_forall hpoint)
      _ = ∑ j : Fin 3, ∑ i : Fin 3, ∫ y, C j i y := by
        rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun i _ => hC j i)]
        apply Finset.sum_congr rfl
        intro j _
        exact integral_finset_sum _ (fun i _ => hC j i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact hu.integral_affineHighComponent_eq_source ht hmean scale e center hΨ hc j i (hk j i)
  change (∫ y, R y) = _
  have hre : (∫ y, R y) = (∫ y, (R y : ℂ)).re := by
    simpa only [Complex.ofReal_re] using integral_re hcast
  rw [hre, hphysical]
  congr 1
  simp only [sum_inner, Fintype.sum_prod_type, P]

end NavierStokes
