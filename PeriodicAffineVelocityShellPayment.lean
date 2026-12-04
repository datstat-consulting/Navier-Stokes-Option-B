import PeriodicAffineVelocityShellGradient
import ParabolicAffineMomentum
import SourcePayment

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
/-- A charge in the transferred velocity-shell work pays physical
    dissipation at the root wavelength from its one-cell profile budget. -/
theorem SolvesOn.root_payment_of_affineShellVelocity_charge
    {T ν origin r s E d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hE : 0 ≤ E) (hd : 0 < d)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (cell : Space)
    (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (Φ : ℝ → Space → Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Ioc a b
    let V := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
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
  intro a b I V work φ hsmooth hdet hcell hmean hbudget hwork hcharge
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
    have hw : SmoothPeriodicSolenoidal w := hu.smoothPeriodicSolenoidal_slice htreg
    have hsq := sq_integral_affineShellVelocityWork_le_gradient hscale (F t) (hdet t ht)
      (center t) (corner t) cell (hsmooth t ht).1 (hsmooth t ht).2 (hcell t ht) hw (hmean t ht)
    have hform (x : Space) : V (x, t) = l⁻¹ • spatialTranspose (F t).toContinuousLinearMap
        (w (affinePosition l (center t) (F t) x)) :=
      parabolicOneForm_eq (fun _ => scale) F (physicalTime scale origin) center u (x, t)
    have hnorm : N t = l⁻¹ * cellIntegral cell (gradientSquared w) :=
      affineGradientIntegral_refl hw.1 hl (center t) cell
    have hN₀ : 0 ≤ N t := by
      rw [hnorm]
      exact mul_nonneg (inv_nonneg.mpr hl.le) (integral_nonneg (gradientSquared_nonneg w))
    have hsq' : (∫ x, dotVelocity (Φ t x) (l⁻¹ • spatialTranspose (F t).toContinuousLinearMap
        (w (affinePosition l (center t) (F t) x)))) ^ 2 ≤
      3 * (∑ i : Fin 3, (2 * (∫ x, ‖φ t i x‖) ^ 2 + ∫ x, ‖φ t i x‖ ^ 2)) * N t := by
      rw [hnorm]
      exact hsq
    rw [Real.norm_eq_abs, sq_abs]
    simp only [work, hform]
    exact hsq'.trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hbudget t ht) (by norm_num : (0 : ℝ) ≤ 3)).trans
          (le_add_of_nonneg_left zero_le_one)) hN₀)
  have hcharge' : d ≤ ‖∫ t in I, work t‖ := by
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_of_le hab.le]
    exact hcharge
  exact root_payment_of_square_work_charge hν hl hab (by positivity) hd hwork hN hpoint hcharge'
    (normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hl hr hrs.le hs cell center)

end NavierStokes
