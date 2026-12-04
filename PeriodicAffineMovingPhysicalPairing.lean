import PeriodicAffineReceiverPullback
import PeriodicAffineTimeTest
import PeriodicAffineIntegratedSourceBound

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private theorem dotVelocity_comm_local (v w : Space) : dotVelocity v w = dotVelocity w v := by
  simp only [dotVelocity, mul_comm]

private theorem dotVelocity_smul_right_local (a : ℝ) (v w : Space) :
    dotVelocity v (a • w) = a * dotVelocity v w := by
  simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dotVelocity_sub_right_local (v w z : Space) :
    dotVelocity v (w - z) = dotVelocity v w - dotVelocity v z := by
  simp only [dotVelocity, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The physical pairing corresponding to the pulled-back one-form
    source includes the frame-transformed receiver, stretching, and
    the velocity derivative in the Taylor remainder direction. -/
noncomputable def physicalAffineLowSourcePairing (e : Space ≃L[ℝ] Space) (center : Space)
    (U w Ψ : Space → Space) : ℝ :=
  let A := fderiv ℝ U center
  let test (x : Space) := e (spatialTranspose e.toContinuousLinearMap (Ψ x))
  ∫ x, dotVelocity (w x) (A (test x)) -
    dotVelocity (test x) (fderiv ℝ w x (spatialAffineRemainder U center (x - center)))

set_option maxHeartbeats 3300000 in
/-- Undo the spatial chart in the signed low-frequency momentum pairing
    itself. The three inverse powers in the one-form source balance
    the determinant-one volume transformation. -/
theorem SolvesOn.affineMovingLowSourceTrace_eq_physical_pairing
    {T ν M origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (ha : 0 < (scale : ℝ))
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hdet : LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (ht : physicalTime scale origin t ∈ Ico 0 T) (hΨ : Continuous (Ψ (physicalTime scale origin t))) :
    let c := center t
    let w (x : Space) := u (x, physicalTime scale origin t)
    let U := periodicLowFrequencyVelocity M w
    parabolicAffineMovingLowSourceTrace scale origin M u center e
      (affinePullbackMovingTest scale origin center e Ψ) t =
      physicalAffineLowSourcePairing (e t) c U w (Ψ (physicalTime scale origin t)) := by
  intro c w U
  let a : ℝ := scale
  let F := e t
  let B : Space →L[ℝ] Space := a⁻¹ • F.toContinuousLinearMap
  let D := spatialTranspose F.toContinuousLinearMap
  let X := affinePosition a c F
  let theta := Ψ (physicalTime scale origin t)
  let A := fderiv ℝ U c
  let Q (x : Space) := F (D (theta x))
  let rem (x : Space) := spatialAffineRemainder U c (x - c)
  let f (x : Space) := dotVelocity (w x) (A (Q x)) - dotVelocity (Q x) (fderiv ℝ w x (rem x))
  let W (z : Spacetime) := spatialTranspose B (w (X z.1))
  let L := a⁻¹ ^ 2 • (F.symm.toContinuousLinearMap.comp (A.comp F.toContinuousLinearMap))
  have hw : ContDiff ℝ 1 w := (hu.smoothPeriodicSolenoidal_slice ht).1.of_le (by simp)
  have hU := (smooth_periodicLowFrequencyVelocity M w).continuous
  have hrem : Continuous rem := by
    change Continuous (fun x => U (c + (x - c)) - U c - A (x - c))
    exact ((hU.comp (continuous_const.add (continuous_id.sub continuous_const))).sub continuous_const).sub
      (A.continuous.comp (continuous_id.sub continuous_const))
  have hQ : Continuous Q := F.continuous.comp (D.continuous.comp hΨ)
  have hf : Continuous f := (continuous_dotVelocity hw.continuous (A.continuous.comp hQ)).sub
    (continuous_dotVelocity hQ ((hw.continuous_fderiv one_ne_zero).clm_apply hrem))
  have hX (y : Space) : X y = B y + c := rfl
  have hXsub (y : Space) : X y - c = B y := by rw [hX, add_sub_cancel_right]
  have htheta (y : Space) : affinePullbackMovingTest scale origin center e Ψ t y = D (theta (X y)) := by
    change D (theta (c + B y)) = D (theta (X y))
    rw [hX, add_comm c]
  have hmap (v : Space) : B (L v) = a⁻¹ ^ 3 • A (F v) := by
    change a⁻¹ • F (a⁻¹ ^ 2 • F.symm (A (F v))) = _
    rw [map_smul, F.apply_symm_apply, smul_smul]
    rw [show a⁻¹ * a⁻¹ ^ 2 = a⁻¹ ^ 3 by ring]
  have hDmul (v : Space) : spatialTranspose B v = a⁻¹ • D v := by
    change spatialTranspose (a⁻¹ • F.toContinuousLinearMap) v = _
    rw [map_smul, ContinuousLinearMap.smul_apply]
  have hpoint (y : Space) :
      dotVelocity (affinePullbackMovingTest scale origin center e Ψ t y)
        (parabolicAffineLowSource a F A (spatialAffineRemainder U c (B y)) W (y, 0)) =
        a⁻¹ ^ 3 * f (X y) := by
    let v := a⁻¹ • F.symm (rem (X y))
    have hv : B v = a⁻¹ ^ 2 • rem (X y) := by
      change a⁻¹ • F (a⁻¹ • F.symm (rem (X y))) = _
      rw [map_smul, F.apply_symm_apply, smul_smul, ← pow_two]
    have hDX : HasFDerivAt X B y := B.hasFDerivAt.add_const c
    have hWy : spatialFDeriv W (y, 0) v =
        spatialTranspose B (fderiv ℝ w (X y) (B v)) :=
      congrArg (fun L : Space →L[ℝ] Space => L v)
        ((spatialTranspose B).hasFDerivAt.comp y ((hw.differentiable one_ne_zero (X y)).hasFDerivAt.comp y hDX)).fderiv
    have hr : spatialAffineRemainder U c (B y) = rem (X y) := by
      change spatialAffineRemainder U c (B y) = spatialAffineRemainder U c (X y - c)
      rw [hXsub]
    have hstretch : dotVelocity (D (theta (X y))) (spatialTranspose L (W (y, 0))) =
        a⁻¹ ^ 3 * dotVelocity (w (X y)) (A (Q (X y))) := by
      rw [dotVelocity_comm_local (D _), dotVelocity_spatialTranspose]
      change dotVelocity (spatialTranspose B (w (X y))) (L (D (theta (X y)))) = _
      rw [dotVelocity_spatialTranspose, hmap, dotVelocity_smul_right_local]
    have htransport : dotVelocity (D (theta (X y))) (spatialFDeriv W (y, 0) v) =
        a⁻¹ ^ 3 * dotVelocity (Q (X y)) (fderiv ℝ w (X y) (rem (X y))) := by
      rw [hWy, hDmul, hv, map_smul (fderiv ℝ w (X y)), map_smul D, smul_smul,
        show a⁻¹ * a⁻¹ ^ 2 = a⁻¹ ^ 3 by ring, dotVelocity_smul_right_local]
      congr 1
      rw [dotVelocity_comm_local (D (theta (X y))), dotVelocity_spatialTranspose]
      exact dotVelocity_comm_local _ _
    rw [htheta, parabolicAffineLowSource, hr]
    change dotVelocity (D (theta (X y))) (spatialTranspose L (W (y, 0)) - spatialFDeriv W (y, 0) v) = _
    rw [dotVelocity_sub_right_local, hstretch, htransport]
    dsimp only [f]
    ring
  have hvolume : (∫ y, f (X y)) = a ^ 3 * ∫ x, f x := by
    simpa only [preimage_univ, Measure.restrict_univ] using
      setIntegral_affinePosition (s := (univ : Set Space)) ha c F hdet hf MeasurableSet.univ
  change (∫ y, dotVelocity (affinePullbackMovingTest scale origin center e Ψ t y)
    (parabolicAffineLowSource a F A (spatialAffineRemainder U c (B y)) W (y, 0))) = ∫ x, f x
  calc
    _ = ∫ y, a⁻¹ ^ 3 * f (X y) := integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = _ := by rw [integral_const_mul, hvolume, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]

set_option maxHeartbeats 2300000 in
/-- Express the signed running affine source in physical time. The
    time Jacobian multiplies the physical work by the square of the root. -/
theorem SolvesOn.affineMovingLowSourceWork_eq_physical_pairing
    {T ν M origin endpoint : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (ha : 0 < (scale : ℝ)) (hend : 0 ≤ endpoint)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hdet : ∀ t ∈ Icc 0 endpoint, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (ht : MapsTo (physicalTime scale origin) (Icc 0 endpoint) (Ico 0 T))
    (hΨ : ∀ t ∈ Icc 0 endpoint, Continuous (Ψ (physicalTime scale origin t))) :
    (∫ t in (0 : ℝ)..endpoint, parabolicAffineMovingLowSourceTrace scale origin M u center e
      (affinePullbackMovingTest scale origin center e Ψ) t) =
      (scale : ℝ) ^ 2 * (∫ q in origin..physicalTime scale origin endpoint,
        let t := normalizedTime scale origin q
        let w (x : Space) := u (x, q)
        physicalAffineLowSourcePairing (e t) (center t) (periodicLowFrequencyVelocity M w) w (Ψ q)) := by
  let finish := physicalTime scale origin endpoint
  let W (t : ℝ) :=
    let w (x : Space) := u (x, physicalTime scale origin t)
    physicalAffineLowSourcePairing (e t) (center t) (periodicLowFrequencyVelocity M w) w
      (Ψ (physicalTime scale origin t))
  have hstart : origin ≤ finish := by
    dsimp only [finish, physicalTime]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hend)
  have hnorm₀ : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnorm : normalizedTime scale origin finish = endpoint := by
    dsimp only [finish, normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    ring
  rw [intervalIntegral.integral_of_le hend, intervalIntegral.integral_of_le hstart]
  calc
    _ = ∫ t in Ioc 0 endpoint, W t := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t h
      have h' := Ioc_subset_Icc_self h
      exact hu.affineMovingLowSourceTrace_eq_physical_pairing scale ha center e Ψ (hdet t h') (ht h') (hΨ t h')
    _ = ∫ q in Ioc origin finish, (scale : ℝ) ^ 2 * W (normalizedTime scale origin q) := by
      symm
      simpa only [hnorm₀, hnorm] using integral_normalizedTime_pullback_real (origin := origin) ha hstart W
    _ = _ := by
      rw [integral_const_mul]
      apply congrArg (fun value : ℝ => (scale : ℝ) ^ 2 * value)
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun q => by
        dsimp only [W]
        rw [physicalTime_normalizedTime ha.ne']

#print axioms SolvesOn.affineMovingLowSourceTrace_eq_physical_pairing
#print axioms SolvesOn.affineMovingLowSourceWork_eq_physical_pairing

end NavierStokes
