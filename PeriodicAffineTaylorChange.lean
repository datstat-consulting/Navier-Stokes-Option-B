import PeriodicAffineReceiverSupport

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- The physical Taylor pairing transforms to the chart remainder drift
    with the determinant-one volume factor kept explicit. -/
theorem affinePullbackMovingTest_taylor_change
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (origin : ℝ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (t : ℝ)
    (hdet : LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (Ψ : ℝ → Space → Space) (hΨ : Continuous (Ψ (physicalTime scale origin t)))
    (U : Space → Space) (hU : ContDiff ℝ 1 U) :
    (∫ y in affinePosition scale (center t) (e t) ⁻¹' periodicCell 0,
      dotVelocity (affinePullbackMovingTest scale origin center e Ψ t y)
        (parabolicAffineRemainderDrift scale (e t) U (center t) y)) =
      (scale : ℝ) ^ 2 * cellIntegral 0 (fun x =>
        dotVelocity (Ψ (physicalTime scale origin t) x)
          (spatialAffineRemainder U (center t) (x - center t))) := by
  let f (x : Space) := dotVelocity (Ψ (physicalTime scale origin t) x)
    (spatialAffineRemainder U (center t) (x - center t))
  have hrem : Continuous (fun x : Space => spatialAffineRemainder U (center t) (x - center t)) := by
    change Continuous (fun x : Space => U (center t + (x - center t)) - U (center t) -
      fderiv ℝ U (center t) (x - center t))
    simp only [add_sub_cancel]
    exact ((hU.continuous.sub continuous_const).sub
      ((fderiv ℝ U (center t)).continuous.comp (continuous_id.sub continuous_const)))
  have hf : Continuous f := continuous_dotVelocity hΨ hrem
  have hpoint (y : Space) :
      dotVelocity (affinePullbackMovingTest scale origin center e Ψ t y)
        (parabolicAffineRemainderDrift scale (e t) U (center t) y) =
          (scale : ℝ)⁻¹ * f (affinePosition scale (center t) (e t) y) := by
    let v := spatialAffineRemainder U (center t) ((scale : ℝ)⁻¹ • e t y)
    have hx : affinePosition scale (center t) (e t) y = center t + (scale : ℝ)⁻¹ • e t y := by
      simp only [affinePosition, add_comm]
    rw [hx]
    change dotVelocity (spatialTranspose (e t).toContinuousLinearMap
      (Ψ (physicalTime scale origin t) (center t + (scale : ℝ)⁻¹ • e t y)))
      ((scale : ℝ)⁻¹ • (e t).symm v) = _
    rw [dotVelocity_spatialTranspose]
    change dotVelocity (Ψ (physicalTime scale origin t) (center t + (scale : ℝ)⁻¹ • e t y))
      ((e t) ((scale : ℝ)⁻¹ • (e t).symm v)) = _
    rw [map_smul, (e t).apply_symm_apply]
    dsimp only [f]
    rw [add_sub_cancel_left]
    simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, v]
  calc
    _ = ∫ y in affinePosition scale (center t) (e t) ⁻¹' periodicCell 0,
        (scale : ℝ)⁻¹ * f (affinePosition scale (center t) (e t) y) :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = (scale : ℝ)⁻¹ * ((scale : ℝ) ^ 3 * cellIntegral 0 f) := by
      rw [integral_const_mul, setIntegral_affinePosition (s := periodicCell 0) hscale (center t) (e t) hdet hf
        (show MeasurableSet (periodicCell 0) from measurableSet_Icc)]
      rfl
    _ = (scale : ℝ) ^ 2 * cellIntegral 0 f := by field_simp [scale.ne_zero] <;> ring

end NavierStokes
