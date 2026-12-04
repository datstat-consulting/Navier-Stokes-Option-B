import PeriodicRecordedAffineAnnularSolenoidalProjection
import PeriodicAffineVelocityShellPayment

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- Moving the affine transpose onto the detector leaves its sampled Fourier
    profile paired with the original coefficients on the same velocity section. -/
theorem integral_affineAnnularShellVelocityWork_eq_sum
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Φ : Space → Space} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) :
    let A : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
    let v := periodicTerminalAnnularVelocity O w
    (∫ x, dotVelocity (Φ x) (scale⁻¹ • spatialTranspose e.toContinuousLinearMap
      (v (affinePosition scale center e x)))) =
      scale⁻¹ * ∑ i : Fin 3, (∑ k ∈ O, velocityFourierCoeff w k i *
        affineScalarFourierTest A center (fun x => (e (Φ x) i : ℂ)) k).re := by
  intro A v
  have hv : SmoothPeriodicSolenoidal v := smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw O
  let φ (i : Fin 3) (x : Space) := e (Φ x) i
  have hφ (i : Fin 3) : Continuous (φ i) := (continuous_apply i).comp (e.continuous.comp hΦ)
  have hφc (i : Fin 3) : HasCompactSupport (φ i) := hΦc.comp_left (g := fun x : Space => e x i) (by simp)
  have hI (i : Fin 3) : Integrable (fun x => φ i x * v (A x + center) i) := by
    apply ((hφ i).mul ((continuous_apply i).comp (hv.1.continuous.comp (A.continuous.add continuous_const)))).integrable_of_hasCompactSupport
    exact (hφc i).mul_right
  have hpart (i : Fin 3) : (∫ x, φ i x * v (A x + center) i) =
      (∑ k ∈ O, velocityFourierCoeff w k i * affineScalarFourierTest A center (fun x => (φ i x : ℂ)) k).re := by
    have h := integral_affineProfile_velocityComponent_eq_series A center (hφ i) (hφc i) hv i
    change _ = (∑' k, velocityFourierCoeff v k i * affineScalarFourierTest A center (fun x => (φ i x : ℂ)) k).re at h
    rw [h]
    apply congrArg Complex.re
    rw [tsum_eq_sum (s := O) (fun k hk => by
      rw [show velocityFourierCoeff v k = _ from velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hO k, if_neg hk]
      simp)]
    exact Finset.sum_congr rfl fun k hk => by
      rw [show velocityFourierCoeff v k = _ from velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hO k, if_pos hk]
  have hdot (x : Space) : dotVelocity (Φ x) (scale⁻¹ • spatialTranspose e.toContinuousLinearMap
      (v (affinePosition scale center e x))) = scale⁻¹ * ∑ i : Fin 3, φ i x * v (A x + center) i := by
    have hcomm (p q : Space) : dotVelocity p q = dotVelocity q p := by simp only [dotVelocity, mul_comm]
    have hsmul (a : ℝ) (p q : Space) : dotVelocity (a • p) q = a * dotVelocity p q := by
      simp [dotVelocity, ← Finset.mul_sum, mul_assoc]
    rw [hcomm (Φ x), hsmul, dotVelocity_spatialTranspose, hcomm (v (affinePosition scale center e x))]
    rfl
  simp_rw [hdot]
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hI i)]
  exact congrArg (scale⁻¹ * ·) (Finset.sum_congr rfl (fun i _ => hpart i))

/-- An annular restriction decreases the physical gradient energy in each
    Fourier mode, on any translated period cell. -/
theorem cellIntegral_gradientSquared_periodicTerminalAnnularVelocity_le
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (cell : Space) :
    cellIntegral cell (gradientSquared (periodicTerminalAnnularVelocity O w)) ≤
      cellIntegral cell (gradientSquared w) := by
  classical
  let v := periodicTerminalAnnularVelocity O w
  have hv : SmoothPeriodicSolenoidal v := smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw O
  have hOriginal := frequency_sq_mul_velocityModeEnergy_hasSum hw.1 hw.2.1 cell
  have hProjected := frequency_sq_mul_velocityModeEnergy_hasSum hv.1 hv.2.1 cell
  have hPoint (k : WaveVector) :
      frequencyMagnitude k ^ 2 * velocityModeEnergy v k ≤
        frequencyMagnitude k ^ 2 * velocityModeEnergy w k := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hCoeff : velocityFourierCoeff v k = if k ∈ O then velocityFourierCoeff w k else 0 :=
      velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hO k
    unfold velocityModeEnergy
    by_cases hk : k ∈ O
    · simp only [hCoeff, if_pos hk, le_rfl]
    · simp only [hCoeff, if_neg hk, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      exact velocityModeEnergy_nonneg w k
  rw [← hProjected.tsum_eq, ← hOriginal.tsum_eq]
  exact hProjected.summable.tsum_le_tsum hPoint hOriginal.summable

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6100000 in
/-- A velocity-shell charge in the preprojected cutoff identity pays
    dissipation on the same original physical ownership interval.
    The velocity is projected before the affine pullback and the gradient
    budget is that of the original solution. -/
theorem SolvesOn.root_payment_of_annularAffineShellVelocity_charge
    {T ν origin r s E d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hE : 0 ≤ E) (hd : 0 < d)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (cell : Space)
    (O : Finset WaveVector) (hO : ∀ k, -k ∈ O ↔ k ∈ O)
    (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (Φ : ℝ → Space → Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Ioc a b
    let v (q : Spacetime) := periodicTerminalAnnularVelocity O (fun x => u (x, q.2)) q.1
    let V := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) v
    let work (t : ℝ) := ∫ x, dotVelocity (Φ t x) (V (x, t))
    let φ (t : ℝ) (i : Fin 3) (x : Space) := F t (Φ t x) i
    (∀ t ∈ I, Continuous (Φ t) ∧ HasCompactSupport (Φ t)) →
    (∀ t ∈ I, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ I, tsupport (Φ t) ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    (∀ t ∈ I, velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0) →
    (∀ t ∈ I, (∑ i : Fin 3, (2 * (∫ x, ‖φ t i x‖) ^ 2 + ∫ x, ‖φ t i x‖ ^ 2)) ≤ E) →
    IntegrableOn work I → d ≤ |∫ t in a..b, work t| →
    (ν * d ^ 2 / ((b - a) * (1 + 3 * E))) * (scale : ℝ)⁻¹ ≤
      (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro a b I v V work φ hsmooth hdet hcell hmean hbudget hwork hcharge
  let l : ℝ := scale
  let N := normalizedGradientIntegral l origin cell center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hl : 0 < l := zero_lt_one.trans_le hscale
  have hab : a < b := mul_lt_mul_of_pos_left (sub_lt_sub_right hrs origin) (sq_pos_of_pos hl)
  have hN : IntegrableOn N I :=
    normalizedGradientIntegral_integrableOn_refl hu.velocitySmooth hl hr hrs.le hs cell center
  have hpoint : ∀ᵐ t ∂volume.restrict I, ‖work t‖ ^ 2 ≤ (1 + 3 * E) * N t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with t ht
    have htreg := physicalTime_mem_Ico hl.ne' hr hs (Ioc_subset_Icc_self ht)
    let w (x : Space) := u (x, physicalTime scale origin t)
    let wO := periodicTerminalAnnularVelocity O w
    have hw : SmoothPeriodicSolenoidal w := hu.smoothPeriodicSolenoidal_slice htreg
    have hwO : SmoothPeriodicSolenoidal wO := smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw O
    have hmeanO : velocityFourierCoeff wO 0 = 0 := by
      have hz : velocityFourierCoeff w 0 = 0 := hmean t ht
      rw [show velocityFourierCoeff wO 0 = if 0 ∈ O then velocityFourierCoeff w 0 else 0 from
        velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hO 0, hz, ite_self]
    have hsq := sq_integral_affineShellVelocityWork_le_gradient hscale (F t) (hdet t ht)
      (center t) (corner t) cell (hsmooth t ht).1 (hsmooth t ht).2 (hcell t ht) hwO hmeanO
    have hform (x : Space) : V (x, t) = l⁻¹ • spatialTranspose (F t).toContinuousLinearMap
        (wO (affinePosition l (center t) (F t) x)) :=
      parabolicOneForm_eq (fun _ => scale) F (physicalTime scale origin) center v (x, t)
    have hnorm : N t = l⁻¹ * cellIntegral cell (gradientSquared w) :=
      affineGradientIntegral_refl hw.1 hl (center t) cell
    have hGrad : l⁻¹ * cellIntegral cell (gradientSquared wO) ≤ N t := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left
        (cellIntegral_gradientSquared_periodicTerminalAnnularVelocity_le hw O hO cell) (inv_nonneg.mpr hl.le)
    have hN₀ : 0 ≤ N t := by
      rw [hnorm]
      exact mul_nonneg (inv_nonneg.mpr hl.le) (integral_nonneg (gradientSquared_nonneg w))
    let Z := ∑ i : Fin 3, (2 * (∫ x, ‖φ t i x‖) ^ 2 + ∫ x, ‖φ t i x‖ ^ 2)
    have hZ : 0 ≤ Z := by
      apply Finset.sum_nonneg
      intro i _
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)
    rw [Real.norm_eq_abs, sq_abs]
    simp only [work, hform]
    exact hsq.trans ((mul_le_mul_of_nonneg_left hGrad (mul_nonneg (by norm_num) hZ)).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hbudget t ht) (by norm_num : (0 : ℝ) ≤ 3)).trans
          (le_add_of_nonneg_left zero_le_one)) hN₀))
  have hcharge' : d ≤ ‖∫ t in I, work t‖ := by
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_of_le hab.le]
    exact hcharge
  exact root_payment_of_square_work_charge hν hl hab (by positivity) hd hwork hN hpoint hcharge'
    (normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hl hr hrs.le hs cell center)

end NavierStokes
