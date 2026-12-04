import AffineMovingPacket
import PeriodicResidualBudget
import Mathlib.Topology.Order.ProjIcc

/-!
# Physical cost of the normalized periodic residual

In three dimensions, the square root of the normalization frequency
converts the periodic velocity coefficients to volume-normalized
coefficients in the parabolic chart. A forcing has the additional inverse
square factor from the time change. In the time-integrated negative
half-derivative norm, the normalized multiplier becomes the physical
multiplier with `scale²` in place of `1`.
-/

open MeasureTheory Set
open scoped Matrix

namespace NavierStokes

/-- A periodic forcing in the parabolic clock and the volume-normalized
    Fourier basis. The phase accounts for translation of the packet center. -/
noncomputable def periodicNormalizedForcingCoeff (scale origin : ℝ) (phase : ℝ → WaveVector → ℂ)
    (force : ℝ → WaveVector → ComplexVelocity) (τ : ℝ) (k : WaveVector) : ComplexVelocity :=
  ((scale⁻¹ ^ 2 * Real.sqrt scale : ℝ) : ℂ) • (phase τ k • force (physicalTime scale origin τ) k)

/-- Volume-normalized velocity coefficients in the same Fourier chart as
    `periodicNormalizedForcingCoeff`. -/
noncomputable def periodicNormalizedVelocityCoeff (scale origin : ℝ) (phase : ℝ → WaveVector → ℂ)
    (velocity : ℝ → WaveVector → ComplexVelocity) (τ : ℝ) (k : WaveVector) : ComplexVelocity :=
  (Real.sqrt scale : ℂ) • (phase τ k • velocity (physicalTime scale origin τ) k)

/-- The squared forcing cost on a finite section, with a frequency offset
    in the inhomogeneous multiplier. -/
noncomputable def periodicSectionForcingCostAtScale (O : Finset WaveVector) (weight : WaveVector → ℝ)
    (scale : ℝ) (force : WaveVector → ComplexVelocity) : ℝ :=
  ∑ k ∈ O, (weight k / Real.sqrt (scale ^ 2 + frequencyMagnitude k ^ 2)) * ∑ i : Fin 3, ‖force k i‖ ^ 2

/-- The forcing density in normalized Fourier coordinates, before time integration. -/
noncomputable def periodicNormalizedForcingCost (O : Finset WaveVector) (weight : WaveVector → ℝ)
    (scale : ℝ) (force : WaveVector → ComplexVelocity) : ℝ :=
  ∑ k ∈ O, (weight k / Real.sqrt (1 + (scale⁻¹ * frequencyMagnitude k) ^ 2)) *
    ∑ i : Fin 3, ‖force k i‖ ^ 2

private theorem norm_sq_periodicNormalizedForcingCoeff {scale origin τ : ℝ} (hscale : 0 < scale)
    {phase : ℝ → WaveVector → ℂ} {force : ℝ → WaveVector → ComplexVelocity}
    {k : WaveVector} (hphase : ‖phase τ k‖ = 1) (i : Fin 3) :
    ‖periodicNormalizedForcingCoeff scale origin phase force τ k i‖ ^ 2 =
      scale⁻¹ ^ 3 * ‖force (physicalTime scale origin τ) k i‖ ^ 2 := by
  simp only [periodicNormalizedForcingCoeff, Pi.smul_apply, smul_eq_mul, norm_mul, hphase, one_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg scale⁻¹) (Real.sqrt_nonneg scale)),
    Real.sq_sqrt hscale.le]
  field_simp [hscale.ne']

private theorem sqrt_normalizedFrequency {scale : ℝ} (hscale : 0 < scale) (freq : ℝ) :
    Real.sqrt (1 + (scale⁻¹ * freq) ^ 2) = scale⁻¹ * Real.sqrt (scale ^ 2 + freq ^ 2) := by
  calc
    _ = Real.sqrt (scale⁻¹ ^ 2 * (scale ^ 2 + freq ^ 2)) := by
      congr 1
      field_simp [hscale.ne']
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg scale⁻¹), Real.sqrt_sq (inv_nonneg.mpr hscale.le)]

/-- The normalized forcing density differs from the physical density with
    the scaled Sobolev denominator by the parabolic time factor. -/
theorem periodicNormalizedForcingCost_eq_atScale {scale origin τ : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (weight : WaveVector → ℝ) {phase : ℝ → WaveVector → ℂ}
    (force : ℝ → WaveVector → ComplexVelocity) (hphase : ∀ k ∈ O, ‖phase τ k‖ = 1) :
    periodicNormalizedForcingCost O weight scale (periodicNormalizedForcingCoeff scale origin phase force τ) =
      scale⁻¹ ^ 2 * periodicSectionForcingCostAtScale O weight scale (force (physicalTime scale origin τ)) := by
  unfold periodicNormalizedForcingCost periodicSectionForcingCostAtScale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hroot : 0 < Real.sqrt (scale ^ 2 + frequencyMagnitude k ^ 2) := by positivity
  simp_rw [norm_sq_periodicNormalizedForcingCoeff hscale (hphase k hk), sqrt_normalizedFrequency hscale]
  rw [← Finset.mul_sum]
  field_simp [hscale.ne', hroot.ne']

/-- Exact cancellation of the critical forcing scale with the parabolic
    time change. -/
theorem intervalIntegral_periodicNormalizedForcingCost_eq {scale : ℝ} (hscale : 0 < scale)
    (origin r s : ℝ) (O : Finset WaveVector) (weight : WaveVector → ℝ)
    (phase : ℝ → WaveVector → ℂ) (force : ℝ → WaveVector → ComplexVelocity)
    (hphase : ∀ τ k, k ∈ O → ‖phase τ k‖ = 1) :
    (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s,
      periodicNormalizedForcingCost O weight scale (periodicNormalizedForcingCoeff scale origin phase force τ)) =
      ∫ t in r..s, periodicSectionForcingCostAtScale O weight scale (force t) := by
  let G (t : ℝ) := periodicSectionForcingCostAtScale O weight scale (force t)
  have hf (τ : ℝ) : periodicNormalizedForcingCost O weight scale
      (periodicNormalizedForcingCoeff scale origin phase force τ) = scale⁻¹ ^ 2 * G (physicalTime scale origin τ) :=
    periodicNormalizedForcingCost_eq_atScale hscale O weight force (hphase τ)
  change _ = ∫ t in r..s, G t
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_comp_physicalTime hscale.ne']
  field_simp [hscale.ne']

theorem periodicSectionForcingCostAtScale_le {scale : ℝ} (hscale : 1 ≤ scale)
    (O : Finset WaveVector) {weight : WaveVector → ℝ} (hweight : ∀ k ∈ O, 0 ≤ weight k)
    (force : WaveVector → ComplexVelocity) :
    periodicSectionForcingCostAtScale O weight scale force ≤ periodicSectionForcingCost O weight force := by
  unfold periodicSectionForcingCostAtScale periodicSectionForcingCost
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply div_le_div_of_nonneg_left (hweight k hk) (Real.sqrt_pos.2 (by positivity))
  apply Real.sqrt_le_sqrt
  exact add_le_add (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hscale 2) le_rfl

/-- A normalized critical forcing cost is bounded by the physical
    `H⁻¹ᐟ²` cost when the normalization frequency is at least one. -/
theorem intervalIntegral_periodicNormalizedForcingCost_le {scale : ℝ} (hscale : 1 ≤ scale)
    (origin : ℝ) {r s : ℝ} (hrs : r ≤ s) (O : Finset WaveVector) {weight : WaveVector → ℝ}
    (hweight : ∀ k ∈ O, 0 ≤ weight k) (phase : ℝ → WaveVector → ℂ) (force : ℝ → WaveVector → ComplexVelocity)
    (hphase : ∀ τ k, k ∈ O → ‖phase τ k‖ = 1) (hforce : ∀ k ∈ O, ContinuousOn (fun t => force t k) (Icc r s)) :
    (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s,
      periodicNormalizedForcingCost O weight scale (periodicNormalizedForcingCoeff scale origin phase force τ)) ≤
      ∫ t in r..s, periodicSectionForcingCost O weight (force t) := by
  rw [intervalIntegral_periodicNormalizedForcingCost_eq (zero_lt_one.trans_le hscale) origin r s O weight phase force hphase]
  have hcont (c : WaveVector → ℝ) : ContinuousOn (fun t => ∑ k ∈ O, c k * ∑ i : Fin 3, ‖force t k i‖ ^ 2) (Icc r s) := by
    apply continuousOn_finset_sum
    intro k hk
    apply ContinuousOn.const_mul
    exact continuousOn_finset_sum _ fun j _ => (((continuous_apply j).comp_continuousOn (hforce k hk)).norm.pow 2)
  exact intervalIntegral.integral_mono_on hrs ((hcont _).intervalIntegrable_of_Icc hrs)
    ((hcont _).intervalIntegrable_of_Icc hrs) fun t _ => periodicSectionForcingCostAtScale_le hscale O hweight (force t)

/-- The weighted transverse forcing cost is bounded by the unprojected
    forcing cost in the same parabolic clock. -/
theorem intervalIntegral_normalizedPeriodicProjectedForcing_le_normalized {scale origin r s : ℝ}
    (hscale : 0 < scale) (hrs : r ≤ s) (O : Finset WaveVector) {weight : WaveVector → ℝ}
    (hweight : ∀ k ∈ O, 0 ≤ weight k) {phase : ℝ → WaveVector → ℂ} {force : ℝ → WaveVector → ComplexVelocity}
    (hforce : ∀ k ∈ O, ContinuousOn (fun t => force t k) (Icc r s))
    {frame : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {q : ℝ → ℝ} (hq : Continuous q) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    (∀ τ ∈ Icc a b, 0 ≤ q τ) →
    (∀ τ ∈ Icc a b, (frame τ)ᵀ * frame τ = 1) →
    (∀ j i, ContinuousOn (fun τ => frame τ j i) (Icc a b)) →
    (∀ k ∈ O, ContinuousOn (fun τ => phase τ k) (Icc a b)) →
    let ρ (τ : ℝ) := transverseBandForcingNorm Measure.count (fun k : {k // k ∈ O} => weight k)
      (fun k => scale⁻¹ * frequencyMagnitude k)
      (fun k => centeredTransverseAmplitude (frame τ) (periodicNormalizedForcingCoeff scale origin phase force τ k))
    (∫ τ in a..b, Real.exp (-(∫ t in τ..b, q t)) * ρ τ ^ 2) ≤
      ∫ τ in a..b, periodicNormalizedForcingCost O weight scale (periodicNormalizedForcingCoeff scale origin phase force τ) := by
  intro a b hq₀ hframe hfc hpc ρ
  let K := {k // k ∈ O}
  have ha : a ≤ b := normalizedTime_monotone scale origin hrs
  let clamp (τ : ℝ) := (projIcc a b ha τ : ℝ)
  let frame₁ (τ : ℝ) := frame (clamp τ)
  let source₁ (τ : ℝ) (k : K) := periodicNormalizedForcingCoeff scale origin phase force (clamp τ) k
  let ω (k : K) := weight k
  let speed (_ : ℝ) (k : K) := scale⁻¹ * frequencyMagnitude k
  have hclamp (τ : ℝ) (hτ : τ ∈ Icc a b) : clamp τ = τ := congrArg Subtype.val (projIcc_of_mem ha hτ)
  have hframe₁ (τ : ℝ) (hτ : τ ∈ Icc a b) : (frame₁ τ)ᵀ * frame₁ τ = 1 := by
    simpa only [frame₁, hclamp τ hτ] using hframe τ hτ
  have hfc₁ (j i : Fin 3) : Continuous fun τ => frame₁ τ j i := (hfc j i).restrict.comp continuous_projIcc
  have hclock : Continuous (physicalTime scale origin) := (continuous_const.mul continuous_id).add continuous_const
  have hclock_map : MapsTo (physicalTime scale origin) (Icc a b) (Icc r s) := by
    intro τ hτ
    have hnz := hscale.ne'
    exact ⟨(physicalTime_normalizedTime hnz origin r).symm.trans_le (physicalTime_monotone scale origin hτ.1),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hnz origin s)⟩
  have hsource (k : K) (i : Fin 3) : Continuous fun τ => source₁ τ k i := by
    have hv : ContinuousOn (fun τ => force (physicalTime scale origin τ) k i) (Icc a b) :=
      (((continuous_apply i).comp_continuousOn (hforce k k.2))).comp hclock.continuousOn hclock_map
    have hc : ContinuousOn (fun τ => periodicNormalizedForcingCoeff scale origin phase force τ k i) (Icc a b) := by
      simp only [periodicNormalizedForcingCoeff, Pi.smul_apply, smul_eq_mul]
      exact ((hpc k k.2).mul hv).const_mul _
    exact hc.restrict.comp continuous_projIcc
  have ht := intervalIntegral_movingProjectedForcing_le (speed := speed) (weight := ω) (q := q)
    ha hq hq₀ (fun k => hweight k k.2) hframe₁ hfc₁ (fun _ => continuous_const) hsource
  dsimp only at ht
  calc
    _ = ∫ τ in a..b, Real.exp (-(∫ t in τ..b, q t)) *
        transverseBandForcingNorm Measure.count ω (speed τ) (fun k => centeredTransverseAmplitude (frame₁ τ) (source₁ τ k)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      have hc := hclamp τ (uIcc_of_le ha ▸ hτ)
      simp only [ρ, frame₁, source₁, ω, speed, hc]
      rfl
    _ ≤ ∫ τ in a..b, ∑ k : K, (ω k / Real.sqrt (1 + speed τ k ^ 2)) * ∑ i, ‖source₁ τ k i‖ ^ 2 := ht
    _ = ∫ τ in a..b, periodicNormalizedForcingCost O weight scale (periodicNormalizedForcingCoeff scale origin phase force τ) := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      simp only [ω, speed, source₁, hclamp τ (uIcc_of_le ha ▸ hτ), periodicNormalizedForcingCost]
      rw [← Finset.sum_attach O]
      rfl

/-- Compare the moving transverse payment in the parabolic clock with the
    physical forcing cost on the original ownership interval. -/
theorem intervalIntegral_normalizedPeriodicProjectedForcing_le {scale origin r s : ℝ}
    (hscale : 1 ≤ scale) (hrs : r ≤ s) (O : Finset WaveVector) {weight : WaveVector → ℝ}
    (hweight : ∀ k ∈ O, 0 ≤ weight k) {phase : ℝ → WaveVector → ℂ} {force : ℝ → WaveVector → ComplexVelocity}
    (hphase : ∀ τ k, k ∈ O → ‖phase τ k‖ = 1) (hforce : ∀ k ∈ O, ContinuousOn (fun t => force t k) (Icc r s))
    {frame : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {q : ℝ → ℝ} (hq : Continuous q) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    (∀ τ ∈ Icc a b, 0 ≤ q τ) →
    (∀ τ ∈ Icc a b, (frame τ)ᵀ * frame τ = 1) →
    (∀ j i, ContinuousOn (fun τ => frame τ j i) (Icc a b)) →
    (∀ k ∈ O, ContinuousOn (fun τ => phase τ k) (Icc a b)) →
    let ρ (τ : ℝ) := transverseBandForcingNorm Measure.count (fun k : {k // k ∈ O} => weight k)
      (fun k => scale⁻¹ * frequencyMagnitude k)
      (fun k => centeredTransverseAmplitude (frame τ) (periodicNormalizedForcingCoeff scale origin phase force τ k))
    (∫ τ in a..b, Real.exp (-(∫ t in τ..b, q t)) * ρ τ ^ 2) ≤
      ∫ t in r..s, periodicSectionForcingCost O weight (force t) := by
  intro a b hq₀ hframe hfc hpc ρ
  exact (intervalIntegral_normalizedPeriodicProjectedForcing_le_normalized (origin := origin) (phase := phase)
    (zero_lt_one.trans_le hscale)
    hrs O hweight hforce hq hq₀ hframe hfc hpc).trans
    (intervalIntegral_periodicNormalizedForcingCost_le hscale origin hrs O hweight phase force hphase hforce)

set_option maxHeartbeats 600000 in
/-- The exact periodic mode equation in the normalized clock. A moving
    center adds the phase derivative to the separately scaled convection
    and viscous terms. -/
theorem SolvesOn.hasDerivWithinAt_periodicNormalizedVelocityCoeff {T ν scale origin r s τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hτ : τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s))
    {phase : ℝ → WaveVector → ℂ} {dphase : ℂ} (k : WaveVector) (i : Fin 3)
    (hphase : HasDerivWithinAt (fun t => phase t k) dphase (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) τ) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let B (t : ℝ) := fullProjectedConvection (c t) (c t)
    let v := periodicNormalizedVelocityCoeff scale origin phase c
    HasDerivWithinAt (fun t => v t k i)
      (-((ν * (scale⁻¹ * frequencyMagnitude k) ^ 2 : ℝ) : ℂ) * v τ k i -
        periodicNormalizedForcingCoeff scale origin phase B τ k i +
        (Real.sqrt scale : ℂ) * dphase * c (physicalTime scale origin τ) k i) J τ := by
  intro J c B v
  let t := physicalTime scale origin τ
  have hclockMap : MapsTo (physicalTime scale origin) J (Icc 0 s) := by
    intro σ hσ
    exact ⟨hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
        (physicalTime_monotone scale origin hσ.1)),
      (physicalTime_monotone scale origin hσ.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hc := hu.hasDerivWithinAt_velocityFourierCoeff_Icc hν hs (hclockMap hτ) k
  let P : ComplexVelocity →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hci : HasDerivWithinAt (fun q => c q k i) (fourierRhs ν (c t) k i) (Icc 0 s) t :=
    P.hasFDerivAt.comp_hasDerivWithinAt t hc
  have htime₀ := hci.scomp τ (physicalTime_hasDerivAt scale origin τ).hasDerivWithinAt hclockMap
  have htime : HasDerivWithinAt (fun q => c (physicalTime scale origin q) k i)
      (((scale⁻¹ ^ 2 : ℝ) : ℂ) * fourierRhs ν (c t) k i) J τ := by
    have hsmul (z : ℂ) : scale⁻¹ ^ 2 • z = ((scale⁻¹ ^ 2 : ℝ) : ℂ) * z := rfl
    rw [← hsmul]
    exact htime₀
  have h := (hphase.mul htime).const_mul (Real.sqrt scale : ℂ)
  have hv : viscousRate ν k = ν * frequencyMagnitude k ^ 2 := by
    simp only [viscousRate, frequencyMagnitude, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg k)]
  convert h using 1
  simp only [v, B, t, periodicNormalizedVelocityCoeff, periodicNormalizedForcingCoeff, fourierRhs,
    hv, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
  ring

/-- The high-input alternative after a late reset also accepts a charge in
    the normalized parabolic clock. -/
theorem SolvesOn.exists_reset_highInputForcingCost_ge_of_normalized {T ν M charge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hT : 0 < T) (hmean : velocityFourierCoeff u₀ 0 = 0) (hcharge : 0 < charge)
    (base : Space) (D : Finset WaveVector) (hD : ∀ k ∈ D, frequencyMagnitude k ≤ M) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let h (t : ℝ) := periodicHighInputModes D (c t)
    let force (t : ℝ) := fullProjectedConvection (c t) (c t)
    ∃ reset ∈ Ico 0 T, ∀ r s, reset ≤ r → r ≤ s → s < T →
      ∀ (O : Finset WaveVector), 0 ∉ O → ∀ (weight : WaveVector → ℝ),
      (∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1) →
      ∀ scale origin, 1 ≤ scale → ∀ phase : ℝ → WaveVector → ℂ, (∀ τ k, k ∈ O → ‖phase τ k‖ = 1) →
      charge ≤ (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s,
        periodicNormalizedForcingCost O weight scale (periodicNormalizedForcingCoeff scale origin phase force τ)) →
      charge / 4 ≤ ∫ t in r..s, periodicSectionForcingCost O weight (fullProjectedConvection (h t) (h t)) := by
  intro c h force
  obtain ⟨reset, hreset, hpayment⟩ := hu.exists_reset_highInputForcingCost_ge hν hT hmean hcharge base D hD
  refine ⟨reset, hreset, ?_⟩
  intro r s hrr hrs hs O hO weight hweight scale origin hscale phase hphase hnorm
  have hr : 0 ≤ r := hreset.1.trans hrr
  have hdec : UniformFourierDecayOn (Icc 0 s) c :=
    uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) (Icc 0 s) := hu.continuousOn_velocityFourierCoeff hs k
  have hf (k : WaveVector) : ContinuousOn (fun t => force t k) (Icc r s) :=
    ((smooth_lerayMode k).continuous.comp_continuousOn (continuousOn_fullConvection hdec hdec hc hc k)).mono
      (Icc_subset_Icc_left hr)
  apply hpayment r s hrr hrs hs O hO weight hweight
  exact hnorm.trans (intervalIntegral_periodicNormalizedForcingCost_le hscale origin hrs O
    (fun k hk => (hweight k hk).1) phase force hphase (fun k _ => hf k))

end NavierStokes
