import OwnershipVelocityParent

/-!
# Annular terminal heat windows

A test supported above a positive normalized frequency has an exponentially
small inherited heat pairing once its backward window is long enough. The
physical window is clipped at the last reset. Its normalized convection
charge gives a calibrated test and a finite interaction-packet bundle.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- A normalized annular window that reduces the inherited pairing from
    the cap `M` to at most half the terminal frontier `A`. -/
noncomputable def ownershipHeatWindowLength (ν ρ A M : ℝ) : ℝ :=
  max 1 (Real.log (2 * M / A)) / (ν * ρ ^ 2)

noncomputable def ownershipHeatWindowStart (ν ρ A M scale r s : ℝ) : ℝ :=
  max r (s - ownershipHeatWindowLength ν ρ A M / scale ^ 2)

theorem ownershipHeatWindowLength_pos {ν ρ A M : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    0 < ownershipHeatWindowLength ν ρ A M :=
  div_pos ((zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _)) (by positivity)

theorem ownershipHeatWindowStart_bounds {ν ρ A M scale r s : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hscale : 0 < scale) (hrs : r < s) :
    let a := ownershipHeatWindowStart ν ρ A M scale r s
    r ≤ a ∧ a < s ∧ normalizedTime scale s s - normalizedTime scale s a ≤ ownershipHeatWindowLength ν ρ A M := by
  intro a
  have hL := ownershipHeatWindowLength_pos (A := A) (M := M) hν hρ
  have hpos : 0 < scale ^ 2 := sq_pos_of_pos hscale
  have ha : s - ownershipHeatWindowLength ν ρ A M / scale ^ 2 ≤ a := le_max_right _ _
  refine ⟨le_max_left _ _, max_lt hrs (sub_lt_self s (div_pos hL hpos)), ?_⟩
  have hlen : s - a ≤ ownershipHeatWindowLength ν ρ A M / scale ^ 2 := by linarith only [ha]
  calc
    _ = (s - a) * scale ^ 2 := by simp only [normalizedTime]; ring
    _ ≤ _ := (le_div_iff₀ hpos).mp hlen

private theorem heatFactor_le_of_frequency_lower {ν t α : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (hα : 0 ≤ α) (k : WaveVector) (hk : α ≤ frequencyMagnitude k) :
    heatFactor ν t k ≤ Real.exp (-(ν * α ^ 2) * t) := by
  have hrate : viscousRate ν k = ν * frequencyMagnitude k ^ 2 := by
    simp only [viscousRate, frequencyMagnitude, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg k)]
  have hk₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα hk 2) hν
  rw [heatFactor, Real.exp_le_exp, hrate]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hk₂) ht

private theorem scaled_profile_power_heat_le {ν t scale B : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (hscale : 0 ≤ scale) (D : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ B ^ 2) :
    scale ^ 3 * (∑ k ∈ D, ‖heatFactor ν t k • v k‖ ^ 2) ≤ B ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (pow_nonneg hscale 3)).trans hv
  have hheat : heatFactor ν t k ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (viscousRate_nonneg hν k)) ht)
  have hheat₀ : 0 ≤ heatFactor ν t k := Real.exp_nonneg _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_real_smul_complexVelocity, abs_of_nonneg hheat₀]
  exact (mul_le_mul_of_nonneg_right hheat (norm_nonneg _)).trans_eq (one_mul _)

/-- At a regular reset a uniform annular test has squared normalized
    pairing bounded by the reset gradient energy divided by the scale. -/
theorem norm_scaled_periodicBandPairing_regular_reset_le_half {scale ρ A B : ℝ}
    (hscale : 0 < scale) (hρ : 0 < ρ) (hA : 0 ≤ A) {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (D : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (hD : ∀ k ∈ D, ρ * scale ≤ frequencyMagnitude k)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ B ^ 2)
    (henergy : 36 * B ^ 2 * cellIntegral 0 (gradientSquared w) ≤ ρ ^ 2 * A ^ 2 * scale) :
    scale ^ 2 * ‖periodicBandPairing D v (velocityFourierCoeff w)‖ ≤ A / 2 := by
  have h := norm_sq_scaled_periodicBandPairing_le_gradient hscale hρ hw 0 D v hD hv
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale] at h
  refine le_of_sq_le_sq (h.trans ?_) (div_nonneg hA (by norm_num))
  have hd : 0 < 4 * ρ ^ 2 * scale := by positivity
  calc
    _ = (36 * B ^ 2 * cellIntegral 0 (gradientSquared w)) / (4 * ρ ^ 2 * scale) := by
      field_simp [hρ.ne', hscale.ne']
      ring
    _ ≤ (ρ ^ 2 * A ^ 2 * scale) / (4 * ρ ^ 2 * scale) := div_le_div_of_nonneg_right henergy hd.le
    _ = (A / 2) ^ 2 := by
      field_simp [hρ.ne', hscale.ne']
      ring

/-- For a sufficiently large annular scale, heat transport of the test
    preserves the half-frontier bound at the regular reset. -/
theorem SolvesOn.norm_scaled_periodicBandPairing_heat_at_reset_le_half {T ν ρ scale r s A B : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hρ : 0 < ρ) (hscale : 0 < scale) (hr : r ∈ Ico 0 T) (hrs : r ≤ s) (hA : 0 ≤ A)
    (D : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (hD : ∀ k ∈ D, ρ * scale ≤ frequencyMagnitude k)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ B ^ 2)
    (henergy : 36 * B ^ 2 * cellIntegral 0 (gradientSquared (fun x => u (x, r))) ≤ ρ ^ 2 * A ^ 2 * scale) :
    scale ^ 2 * ‖periodicBandPairing D (fun k => heatFactor ν (s - r) k • v k)
      (velocityFourierCoeff (fun x => u (x, r)))‖ ≤ A / 2 :=
  norm_scaled_periodicBandPairing_regular_reset_le_half hscale hρ hA (hu.smoothPeriodicSolenoidal_slice hr)
    D _ hD (scaled_profile_power_heat_le hν (sub_nonneg.mpr hrs) hscale.le D v hv) henergy

/-- The inherited physical heat pairing decays at the lower edge of the
    selected annulus, with the Euclidean norm of the Fourier components. -/
theorem norm_periodicBandPairing_heat_le {ν t α : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (hα : 0 ≤ α) (D : Finset WaveVector) (hD : ∀ k ∈ D, α ≤ frequencyMagnitude k)
    (v w : WaveVector → ComplexVelocity) :
    ‖periodicBandPairing D (fun k => heatFactor ν t k • v k) w‖ ≤
      Real.exp (-(ν * α ^ 2) * t) * Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
        Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2) := by
  let d := Real.exp (-(ν * α ^ 2) * t)
  have hd : 0 ≤ d := Real.exp_nonneg _
  have hsum : (∑ k ∈ D, ∑ i : Fin 3, ‖(heatFactor ν t k • v k) i‖ ^ 2) ≤
      d ^ 2 * ∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2 := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    apply Finset.sum_le_sum
    intro i _
    have hH : 0 ≤ heatFactor ν t k := Real.exp_nonneg _
    simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hH, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH (heatFactor_le_of_frequency_lower hν ht hα k (hD k hk)) 2)
      (sq_nonneg _)
  refine (norm_periodicBandPairing_le_component_power D _ w).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd])

private theorem ownershipHeatWindow_exp_le {A M : ℝ} (hA : 0 < A) (hM : 0 < M) :
    Real.exp (-max 1 (Real.log (2 * M / A))) * M ≤ A / 2 := by
  have hratio : 0 < 2 * M / A := by positivity
  have hneg : -max 1 (Real.log (2 * M / A)) ≤ -Real.log (2 * M / A) :=
    neg_le_neg (le_max_right _ _)
  calc
    _ ≤ Real.exp (-Real.log (2 * M / A)) * M := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hneg) hM.le
    _ = _ := by rw [Real.exp_neg, Real.exp_log hratio]; field_simp

/-- After a full normalized window, the scaled inherited pairing is at
    most half the terminal frontier. -/
theorem norm_periodicBandPairing_heat_le_half {ν ρ scale t A M : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hscale : 0 < scale) (ht : 0 ≤ t) (hA : 0 < A) (hM : 0 < M)
    (D : Finset WaveVector) (v w : WaveVector → ComplexVelocity)
    (hD : ∀ k ∈ D, ρ * scale ≤ frequencyMagnitude k)
    (hcap : scale ^ 2 * (Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
      Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2)) ≤ M)
    (hwindow : ownershipHeatWindowLength ν ρ A M ≤ scale ^ 2 * t) :
    scale ^ 2 * ‖periodicBandPairing D (fun k => heatFactor ν t k • v k) w‖ ≤ A / 2 := by
  have hr : 0 < ν * ρ ^ 2 := by positivity
  have hrate : max 1 (Real.log (2 * M / A)) ≤ ν * (ρ * scale) ^ 2 * t := by
    have h := (div_le_iff₀ hr).mp hwindow
    exact h.trans_eq (by ring)
  let e := Real.exp (-(ν * (ρ * scale) ^ 2) * t)
  have hh := norm_periodicBandPairing_heat_le hν.le ht (mul_nonneg hρ.le hscale.le) D hD v w
  calc
    _ ≤ scale ^ 2 * (e * Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
        Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2)) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = e * (scale ^ 2 * (Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
        Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2))) := by ring
    _ ≤ e * M := mul_le_mul_of_nonneg_left hcap (Real.exp_nonneg _)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hM.le).trans
        (ownershipHeatWindow_exp_le hA hM)
      rw [neg_mul]
      exact neg_le_neg hrate

/-- At the clipped annular window start the inherited pairing lies below
    the half frontier, provided it was already below it at the reset. -/
theorem norm_periodicBandPairing_heat_at_window_start_le {ν ρ scale r s A M : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hscale : 0 < scale) (hrs : r < s) (hA : 0 < A) (hM : 0 < M)
    (D : Finset WaveVector) (v : WaveVector → ComplexVelocity) (c : ℝ → WaveVector → ComplexVelocity)
    (hD : ∀ k ∈ D, ρ * scale ≤ frequencyMagnitude k)
    (hcap : ∀ t ∈ Icc r s, scale ^ 2 * (Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
      Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖c t k i‖ ^ 2)) ≤ M)
    (hreset : scale ^ 2 * ‖periodicBandPairing D (fun k => heatFactor ν (s - r) k • v k) (c r)‖ ≤ A / 2) :
    let a := ownershipHeatWindowStart ν ρ A M scale r s
    scale ^ 2 * ‖periodicBandPairing D (fun k => heatFactor ν (s - a) k • v k) (c a)‖ ≤ A / 2 := by
  intro a
  have ha := ownershipHeatWindowStart_bounds (A := A) (M := M) hν hρ hscale hrs
  by_cases har : a = r
  · simpa only [har] using hreset
  have ha' : a = s - ownershipHeatWindowLength ν ρ A M / scale ^ 2 := by
    apply max_eq_right
    by_contra! h
    exact har (max_eq_left h.le)
  refine norm_periodicBandPairing_heat_le_half hν hρ hscale (sub_nonneg.mpr ha.2.1.le)
    hA hM D v (c a) hD (hcap a ⟨ha.1, ha.2.1.le⟩) ?_
  change ownershipHeatWindowLength ν ρ A M ≤ scale ^ 2 * (s - a)
  rw [ha', sub_sub_cancel, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hscale.ne')]

/-- The full convection pairing on the clipped physical window retains at
    least half the normalized terminal frontier. -/
theorem SolvesOn.annular_heat_window_convection_charge {T ν ρ scale r s A M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hρ : 0 < ρ) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hA : 0 < A) (hM : 0 < M) (D : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (hD : ∀ k ∈ D, ρ * scale ≤ frequencyMagnitude k) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
    let a := ownershipHeatWindowStart ν ρ A M scale r s
    (∀ t ∈ Icc r s, scale ^ 2 * (Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
      Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖c t k i‖ ^ 2)) ≤ M) →
    scale ^ 2 * ‖periodicBandPairing D (z r) (c r)‖ ≤ A / 2 →
    A ≤ scale ^ 2 * ‖periodicBandPairing D v (c s)‖ →
    A / 2 ≤ scale ^ 2 * ‖∫ t in Ioc a s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖ := by
  intro c z a hcap hreset hterm
  have ha := ownershipHeatWindowStart_bounds (A := A) (M := M) hν hρ hscale hrs
  have hsmall := norm_periodicBandPairing_heat_at_window_start_le hν hρ hscale hrs hA hM D v c hD hcap hreset
  have hg : (A / 2) / scale ^ 2 ≤ ‖periodicBandPairing D v (c s)‖ - ‖periodicBandPairing D (z a) (c a)‖ := by
    apply (div_le_iff₀ (sq_pos_of_pos hscale)).mpr
    change scale ^ 2 * ‖periodicBandPairing D (z a) (c a)‖ ≤ A / 2 at hsmall
    rw [sub_mul, mul_comm ‖periodicBandPairing D v (c s)‖,
      mul_comm ‖periodicBandPairing D (z a) (c a)‖]
    linarith only [hterm, hsmall]
  have h := hu.heatAdjoint_convection_charge_of_velocity_test_gap (hr := hr.trans ha.1) hν ha.2.1.le hs D v hg
  exact ((div_le_iff₀ (sq_pos_of_pos hscale)).mp h).trans_eq (mul_comm _ _)

set_option maxHeartbeats 750000 in
/-- The physical payment follows from the pointwise bound on the original
    heat test, before calibration in the space-time packet frame. -/
theorem SolvesOn.root_payment_of_annular_heat_window_convection_charge
    {T ν scale a s R B d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (ha : 0 ≤ a) (has : a ≤ s) (hs : s < T)
    (hR : 0 < R) (hB : 0 < B) (base : Space)
    (D : Finset WaveVector) (hD₀ : 0 ∉ D) (v : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ D, frequencyMagnitude k ≤ R * scale)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ B ^ 2) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
    d ≤ scale ^ 2 * ‖∫ t in Ioc a s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖ →
    (ν * d / Real.sqrt (360 * R * B ^ 2)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a s)).toReal := by
  intro c z hphys
  let l := normalizedTime scale s a
  let b := normalizedTime scale s s
  let clock := physicalTime scale s
  let back (τ : ℝ) := z (clock τ)
  let W (τ : ℝ) := periodicBandPairing D (back τ) (fullProjectedConvection (c (clock τ)) (c (clock τ)))
  have hmap : MapsTo clock (Icc l b) (Icc a s) := fun τ hτ =>
    ⟨(physicalTime_normalizedTime hscale.ne' s a).symm.trans_le (physicalTime_monotone scale s hτ.1),
      (physicalTime_monotone scale s hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' s s)⟩
  have htime : Continuous clock := by unfold clock physicalTime; fun_prop
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hc (k : WaveVector) := hu.continuousOn_velocityFourierCoeff hs k
  have hcont (k : WaveVector) : ContinuousOn (fun t => fullProjectedConvection (c t) (c t) k) (Icc a s) := by
    simp only [fullProjectedConvection_eq_leray]
    exact (smooth_lerayMode k).continuous.comp_continuousOn
      ((continuousOn_fullConvection hdec hdec hc hc k).mono (Icc_subset_Icc_left ha))
  have hback (k : WaveVector) : ContinuousOn (fun τ => back τ k) (Icc l b) :=
    (continuousOn_heat_weighted k (continuousOn_const : ContinuousOn (fun _ : ℝ => v k) (Icc a s))).comp
      htime.continuousOn hmap
  have hW : ContinuousOn W (Icc l b) := by
    unfold W periodicBandPairing
    apply continuousOn_finset_sum
    intro k _
    apply continuousOn_finset_sum
    intro i _
    exact (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn (hback k))).mul
      ((continuous_apply i).comp_continuousOn ((hcont k).comp htime.continuousOn hmap))
  have hprofile : ∀ᵐ τ ∂volume.restrict (Ioc l b),
      (∀ k ∈ D, waveDot k (back τ k) = 0) ∧ scale ^ 3 * (∑ k ∈ D, ‖back τ k‖ ^ 2) ≤ B ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc l b))] with τ hτ
    refine ⟨fun k hk => ?_, scaled_profile_power_heat_le hν.le
      (sub_nonneg.mpr (hmap (Ioc_subset_Icc_self hτ)).2) hscale.le D v hv⟩
    change waveDot k (heatFactor ν (s - clock τ) k • v k) = 0
    rw [show heatFactor ν (s - clock τ) k • v k = (heatFactor ν (s - clock τ) k : ℂ) • v k from
      funext fun _ => Complex.real_smul.symm, waveDot_smul, hsol k hk, mul_zero]
  have hpull := integral_normalizedTime_pullback hscale has (origin := s) W
  have hpullPoint (t : ℝ) : W (normalizedTime scale s t) = periodicBandPairing D (z t)
      (fullProjectedConvection (c t) (c t)) := by
    simp only [W, back, clock, physicalTime_normalizedTime hscale.ne']
  simp only [hpullPoint] at hpull
  have hmul := (integral_const_mul (μ := volume.restrict (Ioc a s)) ((scale : ℂ) ^ 2)
    (fun t => periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t)))).symm.trans hpull
  have hcharge : d ≤ ‖∫ τ in Ioc l b, W τ‖ := by
    rw [← hmul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
    exact hphys
  have hWi : IntegrableOn W (Ioc l b) := hW.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hu.root_payment_of_projectedConvection_band_charge (origin := s)
    hν hmean hscale ha has hs base hR hB D hD₀ hband back
    (by simpa only [W, periodicBandPairing_eq_inner] using hWi) hprofile
    (by simpa only [W, periodicBandPairing_eq_inner] using hcharge)

set_option maxHeartbeats 950000 in
/-- A normalized annular velocity hit either has an above-frontier
    inherited reset pairing or yields a calibrated physical test and a
    finite charged packet bundle on the clipped heat window. -/
theorem SolvesOn.annular_heat_window_reset_or_charged_bundle {T ν ρ scale r s A M R B C : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hρ : 0 < ρ) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hA : 0 < A) (hM : 0 < M) (hR : 0 < R) (hB : 0 < B)
    (hC : 0 < C) (D : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (hlo : ∀ k ∈ D, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ D, frequencyMagnitude k ≤ R * scale)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ B ^ 2) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
    let a := ownershipHeatWindowStart ν ρ A M scale r s
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let d := (C / Real.sqrt ν) * (A / 2) /
      (Real.sqrt (ownershipHeatWindowLength ν ρ A M) * Real.sqrt (360 * R * B ^ 2))
    (∀ t ∈ Icc r s, scale ^ 2 * (Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
      Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖c t k i‖ ^ 2)) ≤ M) →
    A ≤ scale ^ 2 * ‖periodicBandPairing D v (c s)‖ →
    A / 2 < scale ^ 2 * ‖periodicBandPairing D (z r) (c r)‖ ∨
      ∃ G : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure a s),
        ‖G‖ = C / Real.sqrt ν ∧ IntegrableOn (fun t => ⟪G t, F t⟫_ℂ) (Ioc a s) ∧
        d ≤ ‖∫ t in Ioc a s, ⟪G t, F t⟫_ℂ‖ ∧
        ∃ K : Finset OwnershipInteractionPacketIndex, d ^ 2 / 2 ≤
          ∑ j ∈ K, ‖∫ t in Ioc a s,
            ⟪(((C / Real.sqrt ν : ℝ) : ℂ) • ownershipInteractionPacketAtom (r := a) (s := s) j) t, F t⟫_ℂ‖ ^ 2 := by
  intro c z a F d hcap hterm
  by_cases hreset : A / 2 < scale ^ 2 * ‖periodicBandPairing D (z r) (c r)‖
  · exact Or.inl hreset
  have ha := ownershipHeatWindowStart_bounds (A := A) (M := M) hν hρ hscale hrs
  have ha₀ : 0 ≤ a := hr.trans ha.1
  have has : a < s := ha.2.1
  have hphys := hu.annular_heat_window_convection_charge hν hρ hscale hr hrs hs hA hM D v hlo hcap
    (not_lt.mp hreset) hterm
  have hD₀ : (0 : WaveVector) ∉ D := by
    intro h
    have hbad := hlo 0 h
    simp [frequencyMagnitude] at hbad
    exact (mul_pos hρ hscale).not_ge hbad
  let a' := normalizedTime scale s a
  let s' := normalizedTime scale s s
  let back (τ : ℝ) (k : WaveVector) := z (physicalTime scale s τ) k
  have hmap : MapsTo (physicalTime scale s) (Icc a' s') (Icc a s) := by
    intro τ hτ
    exact ⟨(physicalTime_normalizedTime hscale.ne' s a).symm.trans_le (physicalTime_monotone scale s hτ.1),
      (physicalTime_monotone scale s hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' s s)⟩
  have htime : Continuous (physicalTime scale s) := by unfold physicalTime; fun_prop
  have hback (k : WaveVector) : ContinuousOn (fun τ => back τ k) (Icc a' s') :=
    ((continuousOn_heat_weighted k (continuousOn_const : ContinuousOn (fun _ : ℝ => v k) (Icc a s))).comp
      htime.continuousOn hmap)
  have hprofile (τ : ℝ) (hτ : τ ∈ Icc a' s') :
      (∀ k ∈ D, waveDot k (back τ k) = 0) ∧ scale ^ 3 * (∑ k ∈ D, ‖back τ k‖ ^ 2) ≤ B ^ 2 := by
    refine ⟨fun k hk => ?_, ?_⟩
    · have he : back τ k = (heatFactor ν (s - physicalTime scale s τ) k : ℂ) • v k := by
        funext i
        exact Complex.real_smul.symm
      rw [he, waveDot_smul, hsol k hk, mul_zero]
    · exact scaled_profile_power_heat_le hν.le (sub_nonneg.mpr (hmap hτ).2) hscale.le D v hv
  let W (τ : ℝ) := periodicBandPairing D (back τ)
    (fullProjectedConvection (c (physicalTime scale s τ)) (c (physicalTime scale s τ)))
  have hpull := integral_normalizedTime_pullback hscale has.le (origin := s) W
  have hW (t : ℝ) : W (normalizedTime scale s t) = periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t)) := by
    simp only [W, back, physicalTime_normalizedTime hscale.ne']
  simp only [hW] at hpull
  have hmul := (integral_const_mul (μ := volume.restrict (Ioc a s)) ((scale : ℂ) ^ 2)
    (fun t => periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t)))).symm.trans hpull
  have hcharge : A / 2 ≤ ‖∫ τ in Ioc a' s', W τ‖ := by
    change A / 2 ≤ ‖∫ τ in Ioc (normalizedTime scale s a) (normalizedTime scale s s), W τ‖
    rw [← hmul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
    exact hphys
  obtain ⟨G, hG, hpair, hchargeG⟩ := hu.exists_ownership_normalized_fullConvectionTest
    (origin := s) hν hmean hscale ha₀ has hs hR.le (show 0 < A / 2 by positivity) hC D hD₀ back hhi
    (fun k _ => hback k) hprofile (by simpa only [W, c, periodicBandPairing_eq_inner] using hcharge)
  have hd : 0 < d := by
    have hL := ownershipHeatWindowLength_pos (A := A) (M := M) hν hρ
    dsimp only [d]
    positivity
  have hab : 0 < s' - a' := by
    have he : s' - a' = scale ^ 2 * (s - a) := by dsimp only [s', a', normalizedTime]; ring
    rw [he]
    exact mul_pos (sq_pos_of_pos hscale) (sub_pos.mpr has)
  have hdG : d ≤ ‖∫ t in Ioc a s, ⟪G t, F t⟫_ℂ‖ := by
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ (C / Real.sqrt ν) * (A / 2))
      (by positivity : 0 < Real.sqrt (s' - a') * Real.sqrt (360 * R * B ^ 2))
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha.2.2) (Real.sqrt_nonneg _))).trans hchargeG
  obtain ⟨K, hK⟩ := hu.exists_finite_ownership_interaction_packet_charge ha₀ has hs G hG (hd.trans_le hdG)
  exact Or.inr ⟨G, hG, hpair, hdG, K,
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd.le hdG 2) (by norm_num)).trans hK⟩

end NavierStokes
