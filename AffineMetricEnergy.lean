import ParabolicAffineMomentum
import RelativeMomentum

/-!
# Kinetic energy in affine one-form coordinates

Raising an index with the inverse metric gives the energy pairing.
Differentiating the inverse transpose shows exactly which stretching
term cancels the derivative of that pairing.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

theorem affineFrame_symm_hasDerivWithinAt {τ : ℝ} {J : Set ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J τ) :
    HasDerivWithinAt (fun s => (F s).symm.toContinuousLinearMap)
      (-((F τ).symm.toContinuousLinearMap.comp (F'.comp (F τ).symm.toContinuousLinearMap))) J τ := by
  let e := F τ
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) e.toUnit).comp_hasDerivWithinAt τ hF
  have hEq (s : ℝ) : Ring.inverse (F s).toContinuousLinearMap = (F s).symm.toContinuousLinearMap :=
    Ring.inverse_unit (F s).toUnit
  have hInv : (↑e.toUnit⁻¹ : Space →L[ℝ] Space) = e.symm.toContinuousLinearMap := rfl
  change HasDerivWithinAt (fun s => Ring.inverse (F s).toContinuousLinearMap) _ J τ at h
  simpa only [hEq, ContinuousLinearMap.neg_apply, hInv,
    ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using h

theorem affineFrame_inverse_coordinate_hasDerivWithinAt {τ : ℝ} {J : Set ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J τ) (y : Space) :
    HasDerivWithinAt (fun s => (F s).symm y) (-(F τ).symm (F' ((F τ).symm y))) J τ := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, map_zero, add_zero] using
    (affineFrame_symm_hasDerivWithinAt hF).clm_apply (hasDerivWithinAt_const τ J y)

noncomputable def affineOneFormEnergy (e : Space ≃L[ℝ] Space) (w : Space) : ℝ :=
  (1 / 2 : ℝ) * squaredSpeed (spatialTranspose e.symm.toContinuousLinearMap w)

theorem affineOneFormEnergy_eq_metric (e : Space ≃L[ℝ] Space) (w : Space) :
    affineOneFormEnergy e w = (1 / 2 : ℝ) * dotVelocity w (affineSharp e w) := by
  unfold affineOneFormEnergy
  congr 1
  rw [show ∀ v : Space, squaredSpeed v = dotVelocity v v from fun v => by
    simp only [squaredSpeed, dotVelocity, pow_two], dotVelocity_spatialTranspose]
  rfl

theorem affineOneFormEnergy_hasDerivWithinAt {τ : ℝ} {J : Set ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    {W : ℝ → Space} {W' : Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J τ)
    (hW : HasDerivWithinAt W W' J τ) :
    let e := F τ
    let stretch := spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (W τ))
    HasDerivWithinAt (fun s => affineOneFormEnergy (F s) (W s))
      (dotVelocity (W' - stretch) (affineSharp e (W τ))) J τ := by
  intro e stretch
  let L := spatialTranspose e.symm.toContinuousLinearMap
  let V (s : ℝ) := spatialTranspose (F s).symm.toContinuousLinearMap (W s)
  have hInverse := affineFrame_symm_hasDerivWithinAt hF
  have hV : HasDerivWithinAt V (L (W' - stretch)) J τ := by
    have h := (spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt τ hInverse).clm_apply hW
    change HasDerivWithinAt V
      (spatialTranspose (-(e.symm.toContinuousLinearMap.comp (F'.comp e.symm.toContinuousLinearMap))) (W τ) +
        L W') J τ at h
    simp only [map_neg, spatialTranspose_comp, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply] at h
    convert h using 1
    dsimp only [stretch, L]
    rw [map_sub]
    abel
  have hEnergy := (squaredSpeed_hasDerivWithinAt hV).const_mul (1 / 2 : ℝ)
  have hdot : dotVelocity (V τ) (L (W' - stretch)) =
      dotVelocity (W' - stretch) (affineSharp e (W τ)) := by
    have hcomm (v w : Space) : dotVelocity v w = dotVelocity w v :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm (V τ), dotVelocity_spatialTranspose]
    rfl
  change HasDerivWithinAt (fun s => affineOneFormEnergy (F s) (W s))
    ((1 / 2 : ℝ) * (2 * dotVelocity (V τ) (L (W' - stretch)))) J τ at hEnergy
  rw [hdot, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at hEnergy
  exact hEnergy

/-- For a frozen one-form the derivative of the metric energy cancels
    the energy contribution of the stretching on the momentum right-hand side. -/
theorem affineOneFormEnergy_hasDerivWithinAt_frozen {τ : ℝ} {J : Set ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J τ) (w : Space) :
    HasDerivWithinAt (fun s => affineOneFormEnergy (F s) w)
      (-dotVelocity (spatialTranspose F' (spatialTranspose (F τ).symm.toContinuousLinearMap w))
        (affineSharp (F τ) w)) J τ := by
  have h := affineOneFormEnergy_hasDerivWithinAt hF (hasDerivWithinAt_const τ J w)
  simpa only [zero_sub, dotVelocity, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using h

noncomputable def affineOneFormDissipation (e : Space ≃L[ℝ] Space)
    (W : Velocity) (z : Spacetime) : ℝ :=
  ∑ i : Fin 3, squaredSpeed (spatialTranspose e.symm.toContinuousLinearMap
    (spatialFDeriv W z (e.symm (basis i))))

noncomputable def parabolicMetricCellEnergy (scale : ℝˣ) (origin : ℝ) (center : ℝ → Space)
    (F : ℝ → Space ≃L[ℝ] Space) (a : Space) (u : Velocity) (τ : ℝ) : ℝ :=
  ∫ y in affinePosition scale (center τ) (F τ) ⁻¹' periodicCell a,
    affineOneFormEnergy (F τ) (affineOneForm (physicalTime scale origin) center
      (parabolicFrame (fun _ => scale) F) u (y, τ))

noncomputable def parabolicMetricCellDissipation (scale : ℝˣ) (origin : ℝ) (center : ℝ → Space)
    (F : ℝ → Space ≃L[ℝ] Space) (a : Space) (u : Velocity) (τ : ℝ) : ℝ :=
  ∫ y in affinePosition scale (center τ) (F τ) ⁻¹' periodicCell a,
    affineOneFormDissipation (F τ) (affineOneForm (physicalTime scale origin) center
      (parabolicFrame (fun _ => scale) F) u) (y, τ)

private theorem squaredSpeed_smul (a : ℝ) (w : Space) : squaredSpeed (a • w) = a ^ 2 * squaredSpeed w := by
  simp only [squaredSpeed, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem parabolicMetricCellEnergy_eq {T origin τ : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (scale : ℝˣ) (hscale : (0 : ℝ) < scale)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hF : LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1)
    (ht : physicalTime scale origin τ ∈ Ico 0 T) (a : Space) :
    parabolicMetricCellEnergy scale origin center F a u τ =
      ((scale : ℝ) / 2) * cellEnergy a (fun x => u (x, physicalTime scale origin τ)) := by
  let f (x : Space) := squaredSpeed (u (x, physicalTime scale origin τ))
  have hf : Continuous f := smooth_squaredSpeed.continuous.comp (smooth_space_slice hu ht).continuous
  have hpoint (y : Space) :
      affineOneFormEnergy (F τ) (affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (y, τ)) =
        ((1 / 2 : ℝ) * (scale : ℝ)⁻¹ ^ 2) * f (affinePosition scale (center τ) (F τ) y) := by
    rw [parabolicOneForm_eq, affineOneFormEnergy, map_smul, spatialTranspose_symm_apply, squaredSpeed_smul]
    exact (mul_assoc _ _ _).symm
  unfold parabolicMetricCellEnergy
  simp_rw [hpoint]
  rw [integral_const_mul (μ := volume.restrict (affinePosition scale (center τ) (F τ) ⁻¹' periodicCell a)),
    setIntegral_affinePosition hscale (center τ) (F τ) hF hf
      (show MeasurableSet (periodicCell a) from measurableSet_Icc)]
  change ((1 / 2 : ℝ) * (scale : ℝ)⁻¹ ^ 2) * ((scale : ℝ) ^ 3 * cellEnergy a
    (fun x => u (x, physicalTime scale origin τ))) = _
  field_simp [scale.ne_zero]

theorem parabolicMetricCellDissipation_eq {T origin τ : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (scale : ℝˣ) (hscale : (0 : ℝ) < scale)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hF : LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1)
    (ht : physicalTime scale origin τ ∈ Ico 0 T) (a : Space) :
    parabolicMetricCellDissipation scale origin center F a u τ =
      (scale : ℝ)⁻¹ * cellIntegral a (gradientSquared (fun x => u (x, physicalTime scale origin τ))) := by
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let U (x : Space) := u (x, clock τ)
  let W := affineOneForm clock center B u
  let e := F τ
  let Φ := affinePosition scale (center τ) e
  have hf : Continuous (gradientSquared U) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (smooth_coordinateDerivative (smooth_velocity_component (smooth_space_slice hu ht) i) j).continuous.pow 2
  have hpoint (y : Space) : affineOneFormDissipation e W (y, τ) =
      (scale : ℝ)⁻¹ ^ 4 * gradientSquared U (Φ y) := by
    have hdir (i : Fin 3) :
        spatialTranspose e.symm.toContinuousLinearMap (spatialFDeriv W (y, τ) (e.symm (basis i))) =
          (scale : ℝ)⁻¹ ^ 2 • spacePartial i u (Φ y, clock τ) (before T) := by
      have h := affineOneForm_spatialFDeriv hu clock center B (y, τ) ht (e.symm (basis i))
      change spatialFDeriv W (y, τ) (e.symm (basis i)) =
        spatialTranspose (B τ).toContinuousLinearMap
          (fderivWithin ℝ u (before T) (B τ y + center τ, clock τ) (B τ (e.symm (basis i)), 0)) at h
      rw [h]
      dsimp only [B]
      rw [parabolicFrame_apply, parabolicFrame_apply, parabolicFrame_toCLM, map_smul,
        ContinuousLinearMap.smul_apply]
      change spatialTranspose e.symm.toContinuousLinearMap ((scale : ℝ)⁻¹ •
        spatialTranspose e.toContinuousLinearMap
          (fderivWithin ℝ u (before T) (Φ y, clock τ) ((scale : ℝ)⁻¹ • e (e.symm (basis i)), 0))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, spatialTranspose_symm_apply]
      have hpair : ((scale : ℝ)⁻¹ • basis i, (0 : ℝ)) = (scale : ℝ)⁻¹ • (basis i, (0 : ℝ)) := by
        ext <;> simp
      rw [hpair, map_smul, smul_smul, ← sq]
      rfl
    simp only [affineOneFormDissipation, hdir, squaredSpeed_smul]
    rw [← Finset.mul_sum, ← pow_mul]
    congr 1
    unfold squaredSpeed gradientSquared
    dsimp only [U, clock]
    simp_rw [coordinateDerivative_vector_slice (hu.differentiableOn (by simp)) ht]
    rw [Finset.sum_comm]
  change (∫ y in Φ ⁻¹' periodicCell a, affineOneFormDissipation e W (y, τ)) =
    (scale : ℝ)⁻¹ * cellIntegral a (gradientSquared U)
  simp_rw [hpoint]
  rw [integral_const_mul (μ := volume.restrict (Φ ⁻¹' periodicCell a))]
  have hset := setIntegral_affinePosition hscale (center τ) e hF hf
    (show MeasurableSet (periodicCell a) from measurableSet_Icc)
  change (∫ y in Φ ⁻¹' periodicCell a, gradientSquared U (Φ y)) =
    (scale : ℝ) ^ 3 * cellIntegral a (gradientSquared U) at hset
  rw [hset]
  field_simp [scale.ne_zero]

/-- On a moving period cell at a fixed root scale, the kinetic energy
    and the metric dissipation obey the exact normalized energy balance. -/
theorem SolvesOn.parabolicMetricCellEnergy_balance {T ν origin r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (scale : ℝˣ) (hscale : (0 : ℝ) < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) :
    let l := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    (∀ τ ∈ Icc l b, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1) →
    parabolicMetricCellEnergy scale origin center F a u b +
        ν * (∫ τ in Ioc l b, parabolicMetricCellDissipation scale origin center F a u τ) =
      parabolicMetricCellEnergy scale origin center F a u l := by
  intro l b hF
  let I := Ioc l b
  have hlb : l ≤ b := normalizedTime_monotone scale origin hrs
  have ht₁ : physicalTime scale origin l ∈ Ico 0 T :=
    physicalTime_mem_Ico scale.ne_zero hr hs (left_mem_Icc.mpr hlb)
  have ht₂ : physicalTime scale origin b ∈ Ico 0 T :=
    physicalTime_mem_Ico scale.ne_zero hr hs (right_mem_Icc.mpr hlb)
  have hE₁ := parabolicMetricCellEnergy_eq hu.velocitySmooth scale hscale center F
    (hF l (left_mem_Icc.mpr hlb)) ht₁ a
  have hE₂ := parabolicMetricCellEnergy_eq hu.velocitySmooth scale hscale center F
    (hF b (right_mem_Icc.mpr hlb)) ht₂ a
  change parabolicMetricCellEnergy scale origin center F a u l =
    ((scale : ℝ) / 2) * cellEnergy a (fun x => u (x, physicalTime scale origin (normalizedTime scale origin r))) at hE₁
  change parabolicMetricCellEnergy scale origin center F a u b =
    ((scale : ℝ) / 2) * cellEnergy a (fun x => u (x, physicalTime scale origin (normalizedTime scale origin s))) at hE₂
  rw [physicalTime_normalizedTime scale.ne_zero] at hE₁ hE₂
  let D := normalizedGradientIntegral scale origin a (fun _ => 0)
    (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hD : ∀ᵐ τ ∂volume.restrict I, parabolicMetricCellDissipation scale origin center F a u τ = D τ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    have ht := physicalTime_mem_Ico scale.ne_zero hr hs (Ioc_subset_Icc_self hτ)
    rw [parabolicMetricCellDissipation_eq hu.velocitySmooth scale hscale center F
      (hF τ (Ioc_subset_Icc_self hτ)) ht a]
    dsimp only [D]
    rw [normalizedGradientIntegral_refl_eq hu.velocitySmooth hscale ht,
      dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht, one_mul]
  have hint := (integral_congr_ae hD).trans
    (normalizedDissipation_integral_eq_refl (origin := origin) hu.velocitySmooth hν hscale hr hrs hs a (fun _ => 0))
  have hμ := dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs a
  let f := dissipationDensity T ν a u
  have hInt : IntegrableOn f (Icc 0 s) := dissipationDensity_integrableOn hu.velocitySmooth hs a
  have hi₁ : IntervalIntegrable f volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr (hInt.mono_set (Icc_subset_Icc_right hrs))
  have hi₂ : IntervalIntegrable f volume r s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hrs).mpr (hInt.mono_set (Icc_subset_Icc_left hr))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  dsimp only [f] at hadd
  have hphys : cellEnergy a (fun x => u (x, s)) + 2 * (dissipationMeasure T ν a u (Ioc r s)).toReal =
      cellEnergy a (fun x => u (x, r)) := by
    rw [hμ]
    linarith only [hadd, periodic_energy_identity hu (hr.trans hrs) hs a,
      periodic_energy_identity hu hr (hrs.trans_lt hs) a]
  rw [hE₁, hE₂, hint]
  have hp : ν * ((scale : ℝ) * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν)) =
      (scale : ℝ) * (dissipationMeasure T ν a u (Ioc r s)).toReal := by field_simp [hν.ne']
  rw [hp]
  linear_combination ((scale : ℝ) / 2) * hphys

end NavierStokes
