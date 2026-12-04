import AffineFrameFrontier

/-!
# Physical dissipation at an affine ellipticity hit

The finite Fourier strain bound and Cauchy–Schwarz convert the ellipticity
frontier into dissipation on the physical interval owned by the chart.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace NavierStokes

/-- Cauchy–Schwarz on a compact time interval, with its length made explicit. -/
theorem sq_integral_le_interval_length_mul_integral_sq {r q : ℝ} (hrq : r < q)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc r q)) (hf₀ : ∀ t ∈ Icc r q, 0 ≤ f t) :
    (∫ t in r..q, f t) ^ 2 ≤ (q - r) * ∫ t in r..q, f t ^ 2 := by
  let μ := ownershipTimeMeasure r q
  have hμ : μ.real univ = q - r := by
    change (volume.restrict (Ioc r q)).real univ = _
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hrq.le)]
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hae : ∀ᵐ t ∂μ, t ∈ Ioc r q := ae_restrict_mem measurableSet_Ioc
  have h₀ : ∀ᵐ t ∂μ, 0 ≤ f t := hae.mono fun t ht => hf₀ t ⟨ht.1.le, ht.2⟩
  have hf₂ : MemLp f 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)]
    exact ((hf.norm.pow 2).intervalIntegrable_of_Icc hrq.le).1
  have hconst : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const 1
  have hfLp : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf₂
  have hconstLp : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := by simpa using hconst
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two h₀
    (Filter.Eventually.of_forall (fun _ => zero_le_one : ∀ _ : ℝ, (0 : ℝ) ≤ 1)) hfLp hconstLp
  have hsqrt : (∫ t in r..q, f t) ≤ Real.sqrt (∫ t in r..q, f t ^ 2) * Real.sqrt (q - r) := by
    simp only [mul_one, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow, integral_const, smul_eq_mul, hμ, mul_one] at h
    simpa only [intervalIntegral.integral_of_le hrq.le] using h
  have hnonneg : 0 ≤ ∫ t in r..q, f t := intervalIntegral.integral_nonneg hrq.le hf₀
  have hsq : 0 ≤ ∫ t in r..q, f t ^ 2 := intervalIntegral.integral_nonneg_of_forall hrq.le fun _ => sq_nonneg _
  calc
    _ ≤ (Real.sqrt (∫ t in r..q, f t ^ 2) * Real.sqrt (q - r)) ^ 2 := pow_le_pow_left₀ hnonneg hsqrt 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hsq, Real.sq_sqrt (sub_nonneg.mpr hrq.le), mul_comm]

private theorem intervalIntegrable_dissipationDensity_on_physicalTime {T ν origin r q : ℝ}
    {u : Velocity} (hu : ContDiffOn ℝ ∞ u (before T)) (scale : ℝˣ) (hrq : r ≤ q)
    (hr : 0 ≤ physicalTime scale origin r) (hq : physicalTime scale origin q < T) (a : Space) :
    IntervalIntegrable (fun t => dissipationDensity T ν a u (physicalTime scale origin t)) volume r q := by
  let clock := physicalTime scale origin
  let σ := (scale : ℝ)⁻¹ ^ 2
  have hσ : 0 < σ := sq_pos_of_ne_zero (inv_ne_zero scale.ne_zero)
  have hrq' : clock r ≤ clock q := add_le_add (mul_le_mul_of_nonneg_left hrq hσ.le) le_rfl
  have hphys : IntervalIntegrable (dissipationDensity T ν a u) volume (clock r) (clock q) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hrq').mpr
      ((dissipationDensity_integrableOn hu hq a).mono_set (Icc_subset_Icc_left hr))
  have h := (hphys.comp_add_right origin).comp_mul_left (c := σ)
  have hr' : (clock r - origin) / σ = r := by
    change (σ * r + origin - origin) / σ = r
    rw [add_sub_cancel_right, mul_comm, mul_div_cancel_right₀ _ hσ.ne']
  have hq' : (clock q - origin) / σ = q := by
    change (σ * q + origin - origin) / σ = q
    rw [add_sub_cancel_right, mul_comm, mul_div_cancel_right₀ _ hσ.ne']
  rwa [hr', hq'] at h

set_option maxHeartbeats 900000 in
/-- The actual physical interval of the first ellipticity hit pays at
    least the squared strain frontier divided by its length and the lattice
    count. The estimate is independent of the initial energy. -/
theorem SolvesOn.exists_first_periodicLowFrequency_affineFrame_payment {T ν origin M r s E : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hM : 1 ≤ M) (hrs : r ≤ s) (hE : 1 < E) (scale : ℝˣ) (a : Space)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) (he₀ : e r = ContinuousLinearEquiv.refl ℝ Space)
    (he : ∀ t ∈ Icc r s, HasDerivWithinAt (fun q => (e q).toContinuousLinearMap)
      ((scale : ℝ)⁻¹ ^ 2 • (fderiv ℝ (periodicLowFrequencyVelocity M
        (fun x => u (x, physicalTime scale origin t))) (center t)).comp (e t).toContinuousLinearMap) (Icc r s) t)
    (hEnd : E ≤ affineFrameEllipticity (e s)) :
    let clock := physicalTime scale origin
    ∃ q ∈ Ioc r s, affineFrameEllipticity (e q) = E ∧
      (∀ t ∈ Ico r q, affineFrameEllipticity (e t) < E) ∧
      ν * (1 - E⁻¹) ^ 2 ≤ 9 * ((annularCutoffModes M).card : ℝ) * E ^ 2 *
        (clock q - clock r) * (dissipationMeasure T ν a u (Ioc (clock r) (clock q))).toReal := by
  intro clock
  obtain ⟨q, hq, hh, hb, hcharge⟩ := hu.exists_first_periodicLowFrequency_affineFrame_crossing
    hν.le hM hrs hE scale center e hclock hc he₀ he hEnd
  refine ⟨q, hq, hh, hb, ?_⟩
  let σ := (scale : ℝ)⁻¹ ^ 2
  let C := (annularCutoffModes M).card
  let A (t : ℝ) := fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
  let D := dissipationDensity T ν a u
  have hσ : 0 < σ := sq_pos_of_ne_zero (inv_ne_zero scale.ne_zero)
  have hsub : Icc r q ⊆ Icc r s := Icc_subset_Icc_right hq.2
  have hc₀ : clock r ∈ Ico 0 T := hclock ⟨le_rfl, hrs⟩
  have hc₁ : clock q ∈ Ico 0 T := hclock ⟨hq.1.le, hq.2⟩
  have hcq : clock r ≤ clock q := add_le_add (mul_le_mul_of_nonneg_left hq.1.le hσ.le) le_rfl
  have hA : ContinuousOn A (Icc r q) :=
    (hu.continuousOn_periodicLowFrequencyStrain hν.le hM hrs scale center hclock hc).mono hsub
  have hCS := sq_integral_le_interval_length_mul_integral_sq hq.1 hA.norm (fun _ _ => norm_nonneg _)
  have hIntD : IntervalIntegrable (fun t => D (clock t)) volume r q :=
    intervalIntegrable_dissipationDensity_on_physicalTime hu.velocitySmooth scale hq.1.le hc₀.1 hc₁.2 a
  have hIntA : IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume r q :=
    (hA.norm.pow 2).intervalIntegrable_of_Icc hq.1.le
  have hstrain : ν * (∫ t in r..q, ‖A t‖ ^ 2) ≤ (9 * (C : ℝ)) * ∫ t in r..q, D (clock t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hq.1.le (hIntA.const_mul ν) (hIntD.const_mul _)
    intro t ht
    have ht₀ := hclock (hsub ht)
    have hw := hu.smoothPeriodicSolenoidal_slice ht₀
    have h := norm_sq_fderiv_periodicLowFrequencyVelocity_le_gradient hw.1 hw.2.1 M a (center t)
    change ν * ‖A t‖ ^ 2 ≤ (9 * (C : ℝ)) * D (clock t)
    rw [show D (clock t) = ν * cellIntegral a (gradientSquared (fun x => u (x, clock t))) from
      dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht₀ a]
    exact (mul_le_mul_of_nonneg_left h hν.le).trans_eq (by ring)
  have hChange : σ * (∫ t in r..q, D (clock t)) = ∫ t in clock r..clock q, D t := by
    simpa only [clock, physicalTime, σ, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_add (a := r) (b := q) (f := D) σ origin)
  have hMeasure : (dissipationMeasure T ν a u (Ioc (clock r) (clock q))).toReal = ∫ t in clock r..clock q, D t :=
    dissipationMeasure_Ioc hu.velocitySmooth hν.le hc₀.1 hcq hc₁.2 a
  have hfrontier : 0 ≤ 1 - E⁻¹ := sub_nonneg.mpr (by simpa only [inv_one] using inv_anti₀ zero_lt_one hE.le)
  have hdiff : σ * (q - r) = clock q - clock r := by dsimp only [clock, physicalTime, σ]; ring
  have hrq₀ : 0 ≤ q - r := sub_nonneg.mpr hq.1.le
  calc
    _ ≤ ν * (E * (σ * ∫ t in r..q, ‖A t‖)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfrontier hcharge 2) hν.le
    _ = (ν * E ^ 2 * σ ^ 2) * (∫ t in r..q, ‖A t‖) ^ 2 := by ring
    _ ≤ (ν * E ^ 2 * σ ^ 2) * ((q - r) * ∫ t in r..q, ‖A t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = (E ^ 2 * σ ^ 2 * (q - r)) * (ν * ∫ t in r..q, ‖A t‖ ^ 2) := by ring
    _ ≤ (E ^ 2 * σ ^ 2 * (q - r)) * ((9 * (C : ℝ)) * ∫ t in r..q, D (clock t)) :=
      mul_le_mul_of_nonneg_left hstrain (by positivity)
    _ = 9 * (C : ℝ) * E ^ 2 * (σ * (q - r)) * (σ * ∫ t in r..q, D (clock t)) := by ring
    _ = _ := by rw [hdiff, hChange, hMeasure]

/-- A short normalized chart with `M³ ≤ scale²` pays this full physical
    amount upon reaching the ellipticity frontier. -/
noncomputable def affineFramePayment (ν E W : ℝ) : ℝ :=
  ν * (1 - E⁻¹) ^ 2 / (1125 * E ^ 2 * W)

theorem affineFramePayment_pos {ν E W : ℝ} (hν : 0 < ν) (hE : 1 < E) (hW : 0 < W) :
    0 < affineFramePayment ν E W := by
  have hfrontier : 0 < 1 - E⁻¹ := sub_pos.mpr (by simpa only [inv_one] using inv_strictAnti₀ zero_lt_one hE)
  unfold affineFramePayment
  positivity

set_option maxHeartbeats 900000 in
/-- On a short ownership interval, a first ellipticity hit records a
    stopping interval at the root scale. Its payment has a positive lower
    bound independent of the scale and cutoff. -/
theorem SolvesOn.exists_paid_affineFrame_interval_of_short_window {T ν origin M r s E W : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hM : 1 ≤ M) (hrs : r ≤ s) (hE : 1 < E) (hW : 0 < W) (scale : ℝˣ) (a : Space)
    (hscale : 1 ≤ (scale : ℝ)) (hcut : M ^ 3 ≤ (scale : ℝ) ^ 2) (hshort : s - r ≤ W)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) (he₀ : e r = ContinuousLinearEquiv.refl ℝ Space)
    (he : ∀ t ∈ Icc r s, HasDerivWithinAt (fun q => (e q).toContinuousLinearMap)
      ((scale : ℝ)⁻¹ ^ 2 • (fderiv ℝ (periodicLowFrequencyVelocity M
        (fun x => u (x, physicalTime scale origin t))) (center t)).comp (e t).toContinuousLinearMap) (Icc r s) t)
    (hEnd : E ≤ affineFrameEllipticity (e s)) :
    let clock := physicalTime scale origin
    let μ := dissipationMeasure T ν a u
    ∃ q ∈ Ioc r s, ∃ w : PaidStoppingInterval μ T (affineFramePayment ν E W),
      w.left = clock r ∧ w.right = clock q ∧ w.scale = (scale : ℝ) ∧
      affineFrameEllipticity (e q) = E ∧ (∀ t ∈ Ico r q, affineFrameEllipticity (e t) < E) ∧
      affineFramePayment ν E W ≤ (μ (Ioc w.left w.right)).toReal := by
  intro clock μ
  obtain ⟨q, hq, hh, hb, hbudget⟩ := hu.exists_first_periodicLowFrequency_affineFrame_payment
    hν hM hrs hE scale a center e hclock hc he₀ he hEnd
  let σ := (scale : ℝ)⁻¹ ^ 2
  let C := ((annularCutoffModes M).card : ℝ)
  let P := (μ (Ioc (clock r) (clock q))).toReal
  have hσ : 0 < σ := sq_pos_of_ne_zero (inv_ne_zero scale.ne_zero)
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hclockLength : clock q - clock r = σ * (q - r) := by dsimp only [clock, physicalTime, σ]; ring
  have hcard : C * σ ≤ 125 := by
    calc
      _ ≤ (5 * M) ^ 3 * σ := mul_le_mul_of_nonneg_right (annularCutoffModes_card_le hM) hσ.le
      _ = 125 * (M ^ 3 * σ) := by ring
      _ ≤ 125 * (((scale : ℝ) ^ 2) * σ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcut hσ.le) (by norm_num)
      _ = _ := by dsimp only [σ]; field_simp [scale.ne_zero]
  have hlength : C * (clock q - clock r) ≤ 125 * W := by
    rw [hclockLength, ← mul_assoc]
    exact mul_le_mul hcard ((sub_le_sub_right hq.2 _).trans hshort) (sub_nonneg.mpr hq.1.le) (by norm_num)
  have hpay₁ : ν * (1 - E⁻¹) ^ 2 ≤ (1125 * E ^ 2 * W) * P := by
    calc
      _ ≤ 9 * C * E ^ 2 * (clock q - clock r) * P := hbudget
      _ = (9 * E ^ 2 * P) * (C * (clock q - clock r)) := by ring
      _ ≤ (9 * E ^ 2 * P) * (125 * W) := mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = _ := by ring
  have hpay : affineFramePayment ν E W ≤ P := by
    apply (div_le_iff₀ (by positivity : 0 < 1125 * E ^ 2 * W)).mpr
    exact hpay₁.trans_eq (mul_comm _ _)
  have hscaled : affineFramePayment ν E W * (scale : ℝ)⁻¹ ≤ P :=
    (mul_le_of_le_one_right (affineFramePayment_pos hν hE hW).le
      (by simpa only [inv_one] using inv_anti₀ zero_lt_one hscale)).trans hpay
  have hleft := hclock (left_mem_Icc.mpr hrs)
  have hright := hclock (show q ∈ Icc r s from ⟨hq.1.le, hq.2⟩)
  have hrq' : clock r < clock q := sub_pos.mp (by rw [hclockLength]; exact mul_pos hσ (sub_pos.mpr hq.1))
  let w : PaidStoppingInterval μ T (affineFramePayment ν E W) :=
    ⟨clock r, clock q, scale, hleft.1, hrq',
      hright.2, zero_lt_one.trans_le hscale, hscaled⟩
  exact ⟨q, hq, w, rfl, rfl, rfl, hh, hb, hpay⟩

set_option maxHeartbeats 800000 in
/-- After a fixed late reset, a chart with a short normalized ownership
    window stays below its ellipticity frontier. The reset is chosen from
    the remaining physical Leray budget before the chart. -/
theorem SolvesOn.exists_lateShort_periodicLowFrequency_affineFrame_safe {T ν E W θ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hT : 0 < T) (hν : 0 < ν) (hE : 1 < E) (hW : 0 < W)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 2 / 3) (a : Space) :
    ∃ t₀ ∈ Ico 0 T, ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → ∀ (origin r s : ℝ), r ≤ s → s - r ≤ W →
      let clock := physicalTime scale origin
      let M := (scale : ℝ) ^ θ
      t₀ ≤ clock r → MapsTo clock (Icc r s) (Ico 0 T) →
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space), ContinuousOn center (Icc r s) →
      e r = ContinuousLinearEquiv.refl ℝ Space →
      (∀ t ∈ Icc r s, HasDerivWithinAt (fun q => (e q).toContinuousLinearMap)
        ((scale : ℝ)⁻¹ ^ 2 • (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
          (center t)).comp (e t).toContinuousLinearMap) (Icc r s) t) →
      ∀ t ∈ Icc r s, affineFrameEllipticity (e t) < E := by
  let μ := dissipationMeasure T ν a u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le a
  obtain ⟨t₀, ht₀, htail⟩ := exists_reset_dissipation_lt hu hν.le hT (affineFramePayment_pos hν hE hW) a
  refine ⟨t₀, ht₀, ?_⟩
  intro scale hscale origin r s hrs hshort clock M hreset hclock center e hc he₀ he t ht
  have hscale₀ : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  have hM : 1 ≤ M := Real.one_le_rpow hscale hθ₀
  have hcut : M ^ 3 ≤ (scale : ℝ) ^ 2 := by
    change ((scale : ℝ) ^ θ) ^ (3 : ℕ) ≤ (scale : ℝ) ^ (2 : ℕ)
    rw [← Real.rpow_natCast ((scale : ℝ) ^ θ) 3, ← Real.rpow_mul hscale₀.le, ← Real.rpow_natCast (scale : ℝ) 2]
    apply Real.rpow_le_rpow_of_exponent_le hscale
    norm_num
    linarith
  by_contra! hEnd
  have hsub : Icc r t ⊆ Icc r s := Icc_subset_Icc_right ht.2
  obtain ⟨_, _, w, hleft, _, _, _, _, hpay⟩ := hu.exists_paid_affineFrame_interval_of_short_window
    hν hM ht.1 hE hW scale a hscale hcut ((sub_le_sub_right ht.2 _).trans hshort)
    center e (fun _ h => hclock (hsub h)) (hc.mono hsub) he₀
    (fun z hz => (he z (hsub hz)).mono hsub) hEnd
  have hstart : t₀ ≤ w.left := hreset.trans hleft.symm.le
  have howned : Ioc w.left w.right ⊆ Ioo t₀ T := fun _ hx =>
    ⟨hstart.trans_lt hx.1, hx.2.trans_lt w.rightLtTerminal⟩
  have hsmall : (μ (Ioc w.left w.right)).toReal < affineFramePayment ν E W :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono howned)).trans_lt htail
  exact (not_lt_of_ge hpay) hsmall

end NavierStokes
