import AnnularFourierFrontier
import PeriodicCoreQuadraticResidual

/-!
# Paid stopping intervals from annular core hits

On a fixed annulus the identity signal stages preserve the solenoidal
velocity coefficients. At a regular reset their normalized energy is
small at large scales. A later hit of the same annulus therefore gives
a paid interval strictly after the reset.
-/

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

private noncomputable abbrev PeriodicSignalIdentity : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  ContinuousLinearMap.id ℂ PeriodicSignalL2

private noncomputable def annularCoreModeFilter (O : Finset WaveVector) : ModeState O →L[ℝ] ModeState O :=
  periodicCoreModeFilter O (periodicCoreSignalFilter O (fun _ => 1) (fun _ => 1)
    (PeriodicSignalIdentity.restrictScalars ℝ) (PeriodicSignalIdentity.restrictScalars ℝ))

private theorem annularCoreModeFilter_apply (O : Finset WaveVector) (x : ModeState O) (k : {n // n ∈ O}) :
    annularCoreModeFilter O x k = lerayMode k.1 (x k) := by
  rw [annularCoreModeFilter, periodicCoreModeFilter_apply]
  congr 1
  funext i
  rw [periodicCoreSignalFilter_apply]
  simp only [periodicCoreOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    periodicModeFunctional_apply, periodicFourierBandCLM_apply, mFourierCoeff_periodicFourierBand,
    if_pos k.2, Complex.ofReal_one, one_mul, mFourierCoeff_periodicModeSynthesis, modeValue_of_mem x k.2]

private theorem physicalTime_strictMono {scale : ℝ} (hscale : 0 < scale) (origin : ℝ) :
    StrictMono (physicalTime scale origin) := by
  intro a b hab
  dsimp only [physicalTime]
  linarith only [mul_lt_mul_of_pos_left hab (sq_pos_of_pos (inv_pos.mpr hscale))]

private noncomputable def annularCoreWindow (ν : ℝ) : ℝ := Real.log 2 / ν

noncomputable def annularCorePayment (ν frontier : ℝ) : ℝ :=
  periodicCoreCrossingPayment ν 1 4 frontier 0 (annularCoreWindow ν)

theorem annularCorePayment_pos {ν frontier : ℝ} (hν : 0 < ν) (hfrontier : 0 < frontier) :
    0 < annularCorePayment ν frontier :=
  periodicCoreCrossingPayment_pos hν (by norm_num) (by norm_num) hfrontier le_rfl
    (div_pos (Real.log_pos (by norm_num)) hν)

private noncomputable def annularVelocityState (u : Velocity) (O : Finset WaveVector) (scale t : ℝ) :
    PeriodicCoreEnergySpace O :=
  periodicCoreEnergyTransport O scale (fun k => velocityFourierCoeff (fun x => u (x, t)) k)

private theorem norm_sq_annularVelocityState {scale : ℝ} (hscale : 0 ≤ scale)
    (u : Velocity) (O : Finset WaveVector) (t : ℝ) :
    ‖annularVelocityState u O scale t‖ ^ 2 =
      scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k := by
  classical
  rw [annularVelocityState, norm_sq_periodicCoreEnergyTransport hscale]
  congr 1
  rw [show (Finset.univ : Finset {k // k ∈ O}) = O.attach by ext k; simp]
  exact Finset.sum_attach O (velocityModeEnergy (fun x => u (x, t)))

set_option maxHeartbeats 2400000 in
/-- If the full annulus is bounded during the prefix, its backward test
    pays on a short window ending at the prescribed observation time. -/
theorem SolvesOn.exists_paid_annular_interval_ending_at_guarded_observation {T ν scale r t δ A ρ R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hν : 0 < ν) (hscale : 0 < scale) (hδ : 0 < δ) (hδA : δ ≤ A)
    (hr : 0 ≤ r) (hrt : r ≤ t) (htT : t < T) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hρ : 0 < ρ) (hR : 0 < R)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (base : Space) (hreset : 4 * (scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, r)) k) < δ ^ 2)
    (hterminal : δ ^ 2 ≤ scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k)
    (hcap : ∀ τ ∈ Icc r t, scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, τ)) k ≤ A ^ 2) :
    let S := Real.log (2 * A / δ) / (ν * ρ ^ 2)
    ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (periodicCoreCrossingPayment ν ρ R δ 0 S),
      r < w.left ∧ w.right = t ∧ w.scale = scale ∧ scale ^ 2 * (w.right - w.left) ≤ S := by
  intro S
  let Y (τ : ℝ) := annularVelocityState u O scale τ
  let E := periodicCoreEnergyTransport O scale
  let P := annularCoreModeFilter O
  have hclock := physicalTime_strictMono hscale r
  have hsmall : ‖Y r‖ < δ / 2 := by
    have hsq : ‖Y r‖ ^ 2 < (δ / 2) ^ 2 := by
      change ‖annularVelocityState u O scale r‖ ^ 2 < (δ / 2) ^ 2
      rw [norm_sq_annularVelocityState hscale.le]
      linarith only [hreset]
    by_contra! h
    exact hsq.not_ge (pow_le_pow_left₀ (by positivity) h 2)
  have hhit : δ ≤ ‖Y t‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change δ ^ 2 ≤ ‖annularVelocityState u O scale t‖ ^ 2
    rw [norm_sq_annularVelocityState hscale.le]
    exact hterminal
  let a := normalizedTime scale r r
  let b := normalizedTime scale r t
  let J := Icc a b
  have hab : a ≤ b := normalizedTime_monotone scale r hrt
  let c (q : ℝ) : ModeState O := fun k => velocityFourierCoeff (fun x => u (x, physicalTime scale r q)) k
  have htime (q : ℝ) (hq : q ∈ J) : physicalTime scale r q ∈ Icc r t :=
    ⟨(physicalTime_normalizedTime hscale.ne' r r).symm.trans_le (hclock.monotone hq.1),
      (hclock.monotone hq.2).trans_eq (physicalTime_normalizedTime hscale.ne' r t)⟩
  have hy (q : ℝ) (hq : q ∈ J) : E (P (c q)) = Y (physicalTime scale r q) := by
    have hreg := physicalTime_mem_Ico hscale.ne' hr htT hq
    have hp : P (c q) = c q := by
      funext k
      rw [annularCoreModeFilter_apply]
      exact lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice hreg) k.1)
    rw [hp]
    rfl
  have hA : 0 < A := hδ.trans_le hδA
  have hsize (q : ℝ) (hq : q ∈ J) : ‖E (P (c q))‖ ≤ A := by
    rw [hy q hq]
    apply le_of_sq_le_sq _ hA.le
    exact (norm_sq_annularVelocityState hscale.le u O _).trans_le (hcap _ (htime q hq))
  have hyb : E (P (c b)) = Y t := (hy b (right_mem_Icc.mpr hab)).trans
    (congrArg Y (physicalTime_normalizedTime hscale.ne' r t))
  let B := ‖Y t‖
  have hB : 0 < B := hδ.trans_le hhit
  let φ : PeriodicCoreEnergySpace O := ((B⁻¹ : ℝ) : ℂ) • Y t
  have hφ : ‖φ‖ = 1 := by
    change ‖((B⁻¹ : ℝ) : ℂ) • Y t‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    exact inv_mul_cancel₀ hB.ne'
  have hphase : δ ≤ |⟪E (P (c b)), φ⟫_ℝ| := by
    have hφReal : (B⁻¹ : ℝ) • Y t = φ := by
      simpa only [φ, Complex.real_smul, mul_one, one_smul] using (smul_assoc (B⁻¹ : ℝ) (1 : ℂ) (Y t)).symm
    have hpair : ⟪Y t, (B⁻¹ : ℝ) • Y t⟫_ℝ = B := by
      calc
        _ = B⁻¹ * ⟪Y t, Y t⟫_ℝ := real_inner_smul_right (Y t) (Y t) B⁻¹
        _ = B⁻¹ * B ^ 2 := congrArg (B⁻¹ * ·) (real_inner_self_eq_norm_sq (Y t))
        _ = _ := by field_simp [hB.ne']
    rw [hyb, ← hφReal, hpair]
    exact hhit.trans (le_abs_self _)
  let F := PeriodicSignalIdentity.restrictScalars ℝ
  have hF : ‖F‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    simp [F, PeriodicSignalIdentity]
  have hbound := periodicCoreEnergyMap_filter_and_derivative_bounds O (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    F F 0 0 (D₀ := 0) (D₂ := 0) (DQ := 0) (DC := 0) le_rfl le_rfl
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    hF hF (by simp) (by simp)
  have hS : 0 < S := by
    apply div_pos _ (mul_pos hν (sq_pos_of_pos hρ))
    apply Real.log_pos
    apply (lt_div_iff₀ hδ).mpr
    linarith only [hδ, hδA]
  obtain ⟨z, _, _, hdec, _, hcross⟩ := hu.exists_periodic_core_backward_crossing_reset_or_payment
    (origin := r) hmean hν hscale hr hrt htT hρ hR hδ hA le_rfl hS le_rfl O hO
    hlo hhi (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => PeriodicSignalIdentity) (fun _ => PeriodicSignalIdentity) (fun _ => 0) (fun _ => 0) φ hφ base
    (fun q _ _ _ => ⟨hasDerivWithinAt_const q J 1, hasDerivWithinAt_const q J 1⟩)
    (fun q _ => ⟨hasDerivWithinAt_const q J F, hasDerivWithinAt_const q J F⟩) continuousOn_const
    (fun _ _ => by simpa only [add_zero] using hbound) hsize hphase
  have hza : ‖z a‖ ≤ 1 := (hdec a (left_mem_Icc.mpr hab)).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hν.le (sq_nonneg ρ))) (sub_nonneg.mpr hab)))
  have hya : E (P (c a)) = Y r := (hy a (left_mem_Icc.mpr hab)).trans
    (congrArg Y (physicalTime_normalizedTime hscale.ne' r r))
  rcases hcross with hbad | ⟨q, hq, _, _, hlength, _, hpay⟩
  · change δ / 2 ≤ |⟪E (P (c a)), z a⟫_ℝ| at hbad
    rw [hya] at hbad
    exact False.elim ((not_le_of_gt hsmall) (hbad.trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hza))))
  · have hleft : r < physicalTime scale r q := (physicalTime_normalizedTime hscale.ne' r r).symm.trans_lt (hclock hq.1)
    have hright : physicalTime scale r q < t := (hclock hq.2).trans_eq (physicalTime_normalizedTime hscale.ne' r t)

    refine ⟨⟨physicalTime scale r q, t, scale, hr.trans hleft.le, hright, htT, hscale, hpay⟩,
      hleft, rfl, rfl, ?_⟩
    have hwidth : scale ^ 2 * (t - physicalTime scale r q) = b - q := by
      dsimp only [b, normalizedTime, physicalTime]
      field_simp [hscale.ne']
      ring
    rw [hwidth]
    exact hlength

set_option maxHeartbeats 2000000 in
/-- A fixed annulus with proportional inner and outer radii retains its
    entire Fourier energy up to the first hit and pays on the last crossing. -/
theorem SolvesOn.exists_paid_annular_interval_with_guard_prefix {T ν scale r s δ ρ R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hν : 0 < ν) (hscale : 0 < scale) (hδ : 0 < δ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hρ : 0 < ρ) (hR : 0 < R)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (base : Space) (hreset : 4 * (scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, r)) k) < δ ^ 2)
    (hterminal : δ ^ 2 ≤ scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, s)) k) :
    let S := Real.log 2 / (ν * ρ ^ 2)
    ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (periodicCoreCrossingPayment ν ρ R δ 0 S),
      r < w.left ∧ w.right ≤ s ∧ w.scale = scale ∧
      δ ^ 2 = scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, w.right)) k ∧
      (∀ τ ∈ Ico r w.right, scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, τ)) k < δ ^ 2) ∧
      scale ^ 2 * (w.right - w.left) ≤ S := by
  intro S
  let Y (t : ℝ) := annularVelocityState u O scale t
  let E := periodicCoreEnergyTransport O scale
  have hYc : ContinuousOn Y (Icc r s) := E.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun k => (hu.continuousOn_velocityFourierCoeff hs k.1).mono (Icc_subset_Icc_left hr))
  have hsmall : ‖Y r‖ < δ / 2 := by
    have hsq : ‖Y r‖ ^ 2 < (δ / 2) ^ 2 := by
      change ‖annularVelocityState u O scale r‖ ^ 2 < (δ / 2) ^ 2
      rw [norm_sq_annularVelocityState hscale.le]
      nlinarith only [hreset]
    by_contra! h
    exact hsq.not_ge (pow_le_pow_left₀ (by positivity) h 2)
  have hhit : δ ≤ ‖Y s‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change δ ^ 2 ≤ ‖annularVelocityState u O scale s‖ ^ 2
    rw [norm_sq_annularVelocityState hscale.le]
    exact hterminal
  obtain ⟨t, ht, htfrontier, hfirst⟩ := exists_first_crossing hrs hYc.norm (hsmall.trans (half_lt_self hδ)) hhit
  have htT : t < T := ht.2.trans_lt hs
  have hcap (τ : ℝ) (hτ : τ ∈ Icc r t) :
      scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, τ)) k ≤ δ ^ 2 := by
    rw [← norm_sq_annularVelocityState hscale.le]
    rcases hτ.2.eq_or_lt with h | h
    · rw [h, htfrontier]
    · exact pow_le_pow_left₀ (norm_nonneg _) (hfirst τ ⟨hτ.1, h⟩).le 2
  obtain ⟨w, hleft, hright, hscale', hWidth⟩ := hu.exists_paid_annular_interval_ending_at_guarded_observation
    hmean hν hscale hδ le_rfl hr ht.1.le htT O hO hρ hR hlo hhi base hreset (by
      rw [← norm_sq_annularVelocityState hscale.le, htfrontier]) hcap
  have hS : Real.log (2 * δ / δ) / (ν * ρ ^ 2) = S := by simp [S, hδ.ne']
  have hPay : periodicCoreCrossingPayment ν ρ R δ 0 S * w.scale⁻¹ ≤
      (dissipationMeasure T ν base u (Ioc w.left w.right)).toReal := by
    simpa only [hS] using w.payment
  refine ⟨⟨w.left, w.right, w.scale, w.leftNonneg, w.leftLtRight, w.rightLtTerminal, w.scalePositive, hPay⟩,
    hleft, hright.trans_le ht.2, hscale', ?_, ?_, hWidth.trans_eq hS⟩
  · rw [hright, ← norm_sq_annularVelocityState hscale.le, htfrontier]
  · rw [hright]
    intro τ hτ
    rw [← norm_sq_annularVelocityState hscale.le]
    exact pow_lt_pow_left₀ (hfirst τ hτ) (norm_nonneg _) (by decide : 2 ≠ 0)

/-- The first hit of the original dyadic annulus supplies its canonical
    detecting prefix and paid interval. -/
theorem SolvesOn.exists_paid_annular_core_interval_of_small_reset_with_prefix {T ν scale r s δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hν : 0 < ν) (hscale : 0 < scale) (hδ : 0 < δ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ 4 * scale)
    (base : Space) (hreset : 4 * (scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, r)) k) < δ ^ 2)
    (hterminal : δ ^ 2 ≤ scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, s)) k) :
    ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
      r < w.left ∧ w.right ≤ s ∧ w.scale = scale ∧
      δ ^ 2 = scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, w.right)) k ∧
      (∀ τ ∈ Ico r w.right, scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, τ)) k < δ ^ 2) ∧
      scale ^ 2 * (w.right - w.left) ≤ Real.log 2 / ν := by
  obtain ⟨w, hleft, hright, hScale, hHit, hBefore, hWidth⟩ :=
    hu.exists_paid_annular_interval_with_guard_prefix hmean hν hscale hδ hr hrs hs O hO
      (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 4 by norm_num)
      (fun k hk => by simpa only [one_mul] using hlo k hk) hhi base hreset hterminal
  have hPay : annularCorePayment ν δ * w.scale⁻¹ ≤
      (dissipationMeasure T ν base u (Ioc w.left w.right)).toReal := by
    simpa only [annularCorePayment, annularCoreWindow, one_pow, mul_one] using w.payment
  exact ⟨⟨w.left, w.right, w.scale, w.leftNonneg, w.leftLtRight, w.rightLtTerminal, w.scalePositive, hPay⟩,
    hleft, hright, hScale, hHit, hBefore, by simpa only [one_pow, mul_one] using hWidth⟩

/-- The canonical annular first hit supplies a paid interval. -/
theorem SolvesOn.exists_paid_annular_core_interval_of_small_reset {T ν scale r s δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hν : 0 < ν) (hscale : 0 < scale) (hδ : 0 < δ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ 4 * scale)
    (base : Space) (hreset : 4 * (scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, r)) k) < δ ^ 2)
    (hterminal : δ ^ 2 ≤ scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, s)) k) :
    ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
      r < w.left ∧ w.right ≤ s ∧ w.scale = scale ∧
        δ ^ 2 = scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, w.right)) k := by
  obtain ⟨w, hLeft, hRight, hScale, hHit, _, _⟩ := hu.exists_paid_annular_core_interval_of_small_reset_with_prefix
    hmean hν hscale hδ hr hrs hs O hO hlo hhi base hreset hterminal
  exact ⟨w, hLeft, hRight, hScale, hHit⟩

/-- The gradient at a fixed reset bounds the initial energy of every
    sufficiently high annular band. -/
theorem SolvesOn.exists_paid_annular_core_interval_with_prefix {T ν scale r s δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hν : 0 < ν) (hscale : 0 < scale) (hδ : 0 < δ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ 4 * scale)
    (base : Space) (hreset : 4 * cellIntegral base (gradientSquared (fun x => u (x, r))) < scale * δ ^ 2)
    (hterminal : δ ^ 2 ≤ scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, s)) k) :
    ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
      r < w.left ∧ w.right ≤ s ∧ w.scale = scale ∧
      δ ^ 2 = scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, w.right)) k ∧
      (∀ τ ∈ Ico r w.right, scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, τ)) k < δ ^ 2) ∧
      scale ^ 2 * (w.right - w.left) ≤ Real.log 2 / ν := by
  apply hu.exists_paid_annular_core_interval_of_small_reset_with_prefix hmean hν hscale hδ hr hrs hs O hO hlo hhi base _ hterminal
  have hw := hu.smoothPeriodicSolenoidal_slice ⟨hr, hrs.trans_lt hs⟩
  have hgrad := periodicCoreBandEnergy_le_gradient hw.1 hw.2.1 hscale (show 0 < (1 : ℝ) by norm_num) base O
    (fun k hk => by simpa only [one_mul] using hlo k hk)
  have henergy : scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, r)) k ≤
      scale⁻¹ * cellIntegral base (gradientSquared (fun x => u (x, r))) := by
    rw [← norm_sq_annularVelocityState hscale.le]
    simpa only [annularVelocityState, one_pow, one_mul] using hgrad
  calc
    _ ≤ 4 * (scale⁻¹ * cellIntegral base (gradientSquared (fun x => u (x, r)))) :=
      mul_le_mul_of_nonneg_left henergy (by norm_num)
    _ = (4 * cellIntegral base (gradientSquared (fun x => u (x, r)))) / scale := by rw [div_eq_mul_inv]; ring
    _ < _ := (div_lt_iff₀ hscale).mpr (by simpa only [mul_comm (δ ^ 2) scale] using hreset)

/-- The paid annular interval when the reset is controlled by the physical gradient. -/
theorem SolvesOn.exists_paid_annular_core_interval {T ν scale r s δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hν : 0 < ν) (hscale : 0 < scale) (hδ : 0 < δ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ 4 * scale)
    (base : Space) (hreset : 4 * cellIntegral base (gradientSquared (fun x => u (x, r))) < scale * δ ^ 2)
    (hterminal : δ ^ 2 ≤ scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, s)) k) :
    ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
      r < w.left ∧ w.right ≤ s ∧ w.scale = scale ∧
        δ ^ 2 = scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, w.right)) k := by
  obtain ⟨w, hLeft, hRight, hScale, hHit, _, _⟩ := hu.exists_paid_annular_core_interval_with_prefix
    hmean hν hscale hδ hr hrs hs O hO hlo hhi base hreset hterminal
  exact ⟨w, hLeft, hRight, hScale, hHit⟩

/-- At a fixed regular time the high-band reset energy is little-o of
    the reciprocal band scale, uniformly over finite frequency sets. -/
theorem SolvesOn.exists_small_band_reset {T ν r ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : r ∈ Ico 0 T) (hε : 0 < ε) :
    ∃ M ≥ (1 : ℝ), ∀ (scale : ℝ) (O : Finset WaveVector), M ≤ scale →
      (∀ k ∈ O, scale ≤ frequencyMagnitude k) →
      4 * (scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, r)) k) < ε / scale := by
  classical
  let w (x : Space) := u (x, r)
  let g (k : WaveVector) := frequencyMagnitude k ^ 2 * velocityModeEnergy w k
  let G := cellIntegral 0 (gradientSquared w)
  have hw := hu.smoothPeriodicSolenoidal_slice hr
  have hsum : HasSum g G := frequency_sq_mul_velocityModeEnergy_hasSum hw.1 hw.2.1 0
  have hgn (k : WaveVector) : 0 ≤ g k := mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg w k)
  have happrox : ∀ᶠ F : Finset WaveVector in atTop, G - ε / 4 < ∑ k ∈ F, g k :=
    hsum.eventually (Ioi_mem_nhds (sub_lt_self _ (by positivity)))
  obtain ⟨F, hF⟩ := eventually_atTop.mp happrox
  let M := 1 + ∑ k ∈ F, frequencyMagnitude k
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => frequencyMagnitude_nonneg k)
  refine ⟨M, hM, fun scale O hscale hlo => ?_⟩
  have hscalePos := zero_lt_one.trans_le (hM.trans hscale)
  have hdisjoint : Disjoint O F := Finset.disjoint_left.mpr fun k hk hFmem => by
    have hbound := Finset.single_le_sum (fun n _ => frequencyMagnitude_nonneg n) hFmem
    have hlt : frequencyMagnitude k < M := lt_of_le_of_lt hbound (by dsimp only [M]; linarith)
    exact (not_le_of_gt hlt) (hscale.trans (hlo k hk))
  have hall := (hsum.summable.sum_le_tsum (O ∪ F) (fun k _ => hgn k)).trans_eq hsum.tsum_eq
  rw [Finset.sum_union hdisjoint] at hall
  have htail : (∑ k ∈ O, g k) < ε / 4 := by linarith only [hall, hF F le_rfl]
  apply (lt_div_iff₀ hscalePos).mpr
  calc
    _ = 4 * ∑ k ∈ O, scale ^ 2 * velocityModeEnergy w k := by rw [← Finset.mul_sum]; ring
    _ ≤ 4 * ∑ k ∈ O, g k := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hscalePos.le (hlo k hk) 2) (velocityModeEnergy_nonneg w k)) (by norm_num)
    _ < ε := by linarith only [htail]

/-- A paid interval with the fixed annular frontier at its terminal time. -/
structure AnnularCoreStoppingInterval {T ν : ℝ} (u : Velocity) (base : Space) where
  paid : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν (annularFourierFrontier ν))
  band : ℤ
  scale_eq : paid.scale = periodicDyadicScale band
  hit : (annularFourierFrontier ν) ^ 2 = paid.scale *
    ∑ k ∈ periodicDyadicBandModes band, velocityModeEnergy (fun x => u (x, paid.right)) k

/-- The same physical first hit records its regular reset, the strict cap
    before the hit, and the length of its paid detecting interval. -/
structure AnnularCoreFirstHit {T ν : ℝ} (u : Velocity) (base : Space)
    extends AnnularCoreStoppingInterval (T := T) (ν := ν) u base where
  reset : ℝ
  resetNonneg : 0 ≤ reset
  resetLtLeft : reset < paid.left
  beforeHit : ∀ t ∈ Ico reset paid.right, paid.scale *
    ∑ k ∈ periodicDyadicBandModes band, velocityModeEnergy (fun x => u (x, t)) k < (annularFourierFrontier ν) ^ 2
  detectingLength : paid.scale ^ 2 * (paid.right - paid.left) ≤ Real.log 2 / ν

theorem AnnularCoreFirstHit.energy_le_on_prefix {T ν : ℝ} {u : Velocity} {base : Space}
    (w : AnnularCoreFirstHit (T := T) (ν := ν) u base) {t : ℝ} (ht : t ∈ Icc w.reset w.paid.right) :
    w.paid.scale * ∑ k ∈ periodicDyadicBandModes w.band, velocityModeEnergy (fun x => u (x, t)) k ≤
      (annularFourierFrontier ν) ^ 2 := by
  rcases ht.2.eq_or_lt with h | h
  · rw [h, ← w.hit]
  · exact (w.beforeHit t ⟨ht.1, h⟩).le

theorem FiniteTerminalTime.exists_annular_core_first_hit_after_reset
    {T ν r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (base : Space) (lower : ℝ) :
    ∃ w : AnnularCoreFirstHit (T := T) (ν := ν) u base, w.reset = r ∧ lower ≤ w.paid.scale := by
  let δ := annularFourierFrontier ν
  let D := cellIntegral base (gradientSquared (fun x => u (x, r)))
  let L := max lower (4 * D / δ ^ 2 + 1)
  have hδ := annularFourierFrontier_pos hν
  obtain ⟨s, hs, j, hlarge, hterminal⟩ := hT.exists_annular_fourierFrontier_after_reset hu hν hr L
  let scale := periodicDyadicScale j
  have hL : L ≤ scale := (le_max_right _ _).trans hlarge
  have hreset : 4 * D < scale * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp
    ((lt_add_one _).trans_le ((le_max_right _ _).trans hL))
  obtain ⟨w, hleft, _, hscale, hhit, hbefore, hlen⟩ := hu.exists_paid_annular_core_interval_with_prefix
    hmean hν (periodicDyadicScale_pos j) hδ hr.1 hs.1.le hs.2 (periodicDyadicBandModes j) (periodicDyadicBandModes_zero_notMem j)
    (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le) (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le)
    base hreset hterminal
  have hhit' : δ ^ 2 = w.scale * ∑ k ∈ periodicDyadicBandModes j,
      velocityModeEnergy (fun x => u (x, w.right)) k := by rw [hscale]; exact hhit
  refine ⟨⟨⟨w, j, hscale, hhit'⟩, r, hr.1, hleft, ?_, ?_⟩, rfl, ?_⟩
  · simpa only [hscale] using hbefore
  · simpa only [hscale] using hlen
  · exact ((le_max_left _ _).trans hL).trans_eq hscale.symm

theorem FiniteTerminalTime.exists_annular_core_stopping_interval_after_reset
    {T ν r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (base : Space) (lower : ℝ) :
    ∃ w : AnnularCoreStoppingInterval (T := T) (ν := ν) u base, r < w.paid.left ∧ lower ≤ w.paid.scale := by
  obtain ⟨w, hr', hscale⟩ := hT.exists_annular_core_first_hit_after_reset hu hν hmean hr base lower
  exact ⟨w.toAnnularCoreStoppingInterval, hr' ▸ w.resetLtLeft, hscale⟩

theorem FiniteTerminalTime.exists_chronological_annular_core_first_hits
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (base : Space) :
    ∃ w : ℕ → AnnularCoreFirstHit (T := T) (ν := ν) u base,
      (∀ n, (w n).paid.right < (w (n + 1)).paid.left) ∧
      Tendsto (fun n => (w n).paid.scale) atTop atTop ∧ Tendsto (fun n => (w n).paid.right) atTop (𝓝 T) := by
  obtain ⟨w, hw, hchrono, hscale, hleft⟩ := exists_chronological_paid_intervals_with hT.1
    (fun p => ∃ I : AnnularCoreFirstHit (T := T) (ν := ν) u base, I.paid = p) (fun r hr q => by
      obtain ⟨v, hr', hscale⟩ := hT.exists_annular_core_first_hit_after_reset hu hν hmean hr base q
      exact ⟨v.paid, ⟨v, rfl⟩, hr' ▸ v.resetLtLeft, hscale⟩)
  have hright : Tendsto (fun n => (w n).right) atTop (𝓝 T) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n => (w n).rightLtTerminal.trans hb⟩
    filter_upwards [(tendsto_order.1 hleft).1 b hb] with n hn
    exact hn.trans (w n).leftLtRight
  choose I hI using hw
  refine ⟨I, fun n => ?_, ?_, ?_⟩
  · simpa only [hI] using hchrono n
  · simpa only [hI] using hscale
  · simpa only [hI] using hright

theorem FiniteTerminalTime.exists_chronological_annular_core_stopping_intervals
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (base : Space) :
    ∃ w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base,
      (∀ n, (w n).paid.right < (w (n + 1)).paid.left) ∧
      Tendsto (fun n => (w n).paid.scale) atTop atTop ∧ Tendsto (fun n => (w n).paid.right) atTop (𝓝 T) := by
  obtain ⟨w, horder, hscale, hright⟩ := hT.exists_chronological_annular_core_first_hits hu hν hmean base
  exact ⟨fun n => (w n).toAnnularCoreStoppingInterval, horder, hscale, hright⟩

/-- The charged ledger and the canonical annular caps use the same chronological hits. -/
theorem FiniteTerminalTime.exists_charged_annular_core_scale_chain_with_first_hits
    {T ν ratio : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (base : Space) (hRatio : 1 < ratio) :
    ∃ w : ℕ → AnnularCoreFirstHit (T := T) (ν := ν) u base, ∃ chain : ChargedScaleChain,
      (∀ n, chain.scale n = (w n).paid.scale ∧
        chain.payment n = (dissipationMeasure T ν base u (Ioc (w n).paid.left (w n).paid.right)).toReal) ∧
      (∀ n, (w n).paid.right < (w (n + 1)).paid.left) ∧
      Tendsto (fun n => (w n).paid.right) atTop (𝓝 T) := by
  obtain ⟨w, horder, hscale, hright⟩ := hT.exists_chronological_annular_core_first_hits hu hν hmean base
  exact ⟨w, chargedScaleChain_of_chronological_intervals hu hν.le base hRatio
    (annularCorePayment_pos hν (annularFourierFrontier_pos hν)) (fun n => (w n).paid) horder hscale,
    fun _ => ⟨rfl, rfl⟩, horder, hright⟩

theorem FiniteTerminalTime.exists_charged_annular_core_scale_chain
    {T ν ratio : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (base : Space) (hRatio : 1 < ratio) :
    Nonempty ChargedScaleChain := by
  obtain ⟨_, chain, _, _, _⟩ := hT.exists_charged_annular_core_scale_chain_with_first_hits hu hν hmean base hRatio
  exact ⟨chain⟩

end NavierStokes
