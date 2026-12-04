import PeriodicCoreDetector

/-!
# Exact periodic core evolution in a finite Fourier section

A moving filter acts on the physical velocity modes in the parabolic clock.
The equation records the moving-filter term, the diffusion commutator,
and the separate quadratic terms from the finite section and its exterior.
-/

open MeasureTheory Set
open scoped Topology

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The mode equation holds on both sides of each point of a closed
    regular prefix, in the sense of the derivative within that prefix. -/
theorem SolvesOn.hasDerivWithinAt_velocityFourierCoeff_Icc {T ν s t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hs : s < T) (ht : t ∈ Icc 0 s) (k : WaveVector) :
    let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
    HasDerivWithinAt (fun q => c q k) (fourierRhs ν (c t) k) (Icc 0 s) t := by
  intro c
  have hs₀ : 0 ≤ s := ht.1.trans ht.2
  let d (q : ℝ) := fourierRhs ν (c q) k
  have hc (j : WaveVector) : ContinuousOn (fun q => c q j) (Icc 0 s) := hu.continuousOn_velocityFourierCoeff hs j
  have hd : ContinuousOn d (Icc 0 s) := continuousOn_fourierRhs
    (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs) hc ν k
  let P := intervalPrimitiveExtension hs₀ (fun q => c q k) d
  have hP (q : ℝ) (hq : q ∈ Icc 0 s) : P q = c q k := by
    have hI : (∫ r in 0..q, d (projIcc 0 s hs₀ r)) = ∫ r in 0..q, d r := by
      apply intervalIntegral.integral_congr
      intro r hr
      change d (projIcc 0 s hs₀ r) = d r
      rw [projIcc_of_mem hs₀ (Icc_subset_Icc_right hq.2 (uIcc_of_le hq.1 ▸ hr))]
    change c 0 k + (∫ r in 0..q, d (projIcc 0 s hs₀ r)) = c q k
    rw [hI]
    change c 0 k + (∫ r in 0..q, fourierRhs ν (c r) k) = c q k
    rw [hu.integral_fourierRhs_eq_sub hν (r := 0) le_rfl hq.1 (hq.2.trans_lt hs) k]
    abel
  have h := intervalPrimitiveExtension_hasDerivAt hs₀ (a := fun q => c q k) hd t
  rw [projIcc_of_mem hs₀ ht] at h
  exact h.hasDerivWithinAt.congr (fun q hq => (hP q hq).symm) (hP t ht).symm

private theorem fullProjectedConvection_add_second {a b c : WaveVector → ComplexVelocity}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) (hc : Summable (fun k => ‖c k‖))
    (k : WaveVector) :
    fullProjectedConvection a (b + c) k = fullProjectedConvection a b k + fullProjectedConvection a c k := by
  unfold fullProjectedConvection
  have he (l : WaveVector) : convectionSummand k a (b + c) l = convectionSummand k a b l + convectionSummand k a c l := by
    simp only [convectionSummand, Pi.add_apply, smul_add]
  simp_rw [he]
  rw [(summable_norm_convectionSummand ha hb k).of_norm.tsum_add (summable_norm_convectionSummand ha hc k).of_norm,
    smul_add]
  simp only [lerayMode, waveDot_add_value, add_div, add_smul]
  abel

/-- The complete quadratic term splits into the internal term, the three
    terms with the in-band complement, and the two terms with the exterior.
    The exterior terms keep the full input where required. -/
theorem fullProjectedConvection_section_core_split {c w y : WaveVector → ComplexVelocity}
    (hc : Summable (fun k => ‖c k‖)) (hw : Summable (fun k => ‖w k‖)) (hy : Summable (fun k => ‖y k‖))
    (k : WaveVector) :
    fullProjectedConvection c c k = fullProjectedConvection y y k +
      (fullProjectedConvection (w - y) y k + fullProjectedConvection y (w - y) k +
        fullProjectedConvection (w - y) (w - y) k) +
      (fullProjectedConvection (c - w) c k + fullProjectedConvection w (c - w) k) := by
  have h₁ := fullProjectedConvection_diag_sub hc hw k
  have h₂ := fullProjectedConvection_diag_sub hw hy k
  have h₃ := fullProjectedConvection_add_second (summable_fourier_norm_sub hw hy) hy
    (summable_fourier_norm_sub hw hy) k
  change fullProjectedConvection (w - y) (y + (w - y)) k =
    fullProjectedConvection (w - y) y k + fullProjectedConvection (w - y) (w - y) k at h₃
  rw [show y + (w - y) = w by abel] at h₃
  rw [h₃] at h₂
  calc
    _ = fullProjectedConvection w w k +
        (fullProjectedConvection (c - w) c k + fullProjectedConvection w (c - w) k) := by
      rw [← h₁]
      abel
    _ = _ := by rw [sub_eq_iff_eq_add.mp h₂]; abel

/-- The viscous multiplier restricted to a finite section. -/
noncomputable def sectionViscousModes (ν : ℝ) {O : Finset WaveVector} (a : ModeState O) : ModeState O :=
  fun k => (viscousRate ν k : ℂ) • a k

/-- Restrict the full projected convolution to its finite output section. -/
noncomputable def sectionProjectedConvection (O : Finset WaveVector) (a b : WaveVector → ComplexVelocity) : ModeState O :=
  fun k => fullProjectedConvection a b k

/-- The exact core equation for a differentiable filter on a fixed physical
    Fourier section. The three mixed core terms keep the in-band complement
    separate from the terms containing input modes outside the section. -/
theorem SolvesOn.hasDerivWithinAt_periodic_filtered_core {T ν scale origin r s τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hτ : τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s))
    (O : Finset WaveVector) (P : ℝ → ModeState O →L[ℝ] ModeState O) (P' : ModeState O →L[ℝ] ModeState O)
    (hP : HasDerivWithinAt P P' (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) τ) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let x (t : ℝ) : ModeState O := fun k => c t k
    let y (t : ℝ) := P t (x t)
    let w := modeValue O (x τ)
    let v := modeValue O (y τ)
    let d := w - v
    let e := c τ - w
    let B := sectionProjectedConvection O
    let σ := scale⁻¹ ^ 2
    let D := sectionViscousModes (O := O) ν
    HasDerivWithinAt y
      (-(σ • D (y τ)) + (-(σ • P τ (B v v)) +
        (P' (x τ) + σ • (D (y τ) - P τ (D (x τ))) - σ • P τ (B d v) - σ • P τ (B v d) -
          σ • P τ (B d d) - σ • P τ (B e (c τ)) - σ • P τ (B w e)))) J τ := by
  intro J c x y w v d e B σ D
  have htime : MapsTo (physicalTime scale origin) J (Icc 0 s) := by
    intro t ht
    exact ⟨hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
      (physicalTime_monotone scale origin ht.1)),
      (physicalTime_monotone scale origin ht.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hx : HasDerivWithinAt x (σ • (-(B (c τ) (c τ)) - D (x τ))) J τ := by
    apply hasDerivWithinAt_pi.mpr
    intro k
    have h := hu.hasDerivWithinAt_velocityFourierCoeff_Icc hν hs (htime hτ) k
    exact h.scomp τ (physicalTime_hasDerivAt scale origin τ).hasDerivWithinAt htime
  have hc : Summable (fun k => ‖c τ k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using
      summable_weighted_velocityFourierCoeff (hu.smoothPeriodicSolenoidal_slice ⟨(htime hτ).1, (htime hτ).2.trans_lt hs⟩) 0
  have hB : B (c τ) (c τ) = B v v + (B d v + B v d + B d d) + (B e (c τ) + B w e) := by
    funext k
    exact fullProjectedConvection_section_core_split hc (summable_modeValue_norm (x τ)) (summable_modeValue_norm (y τ)) k
  have h := hP.clm_apply hx
  refine h.congr_deriv ?_
  rw [hB]
  simp only [map_smul, map_sub, map_add, map_neg]
  module

private noncomputable def periodicBandReal (O : Finset WaveVector) (p : WaveVector → ℝ) :
    PeriodicSignalL2 →L[ℝ] PeriodicSignalL2 :=
  ∑ k ∈ O, p k • (((periodicModeFunctional k).smulRight (UnitAddTorus.mFourierBasis k)).restrictScalars ℝ)

private theorem periodicBandReal_apply (O : Finset WaveVector) (p : WaveVector → ℝ) (f : PeriodicSignalL2) :
    periodicBandReal O p f = periodicFourierBand O p f := by
  rw [← periodicFourierBandCLM_apply]
  simp only [periodicBandReal, periodicFourierBandCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  let g := (periodicModeFunctional k).smulRight (UnitAddTorus.mFourierBasis k) f
  change p k • g = (p k : ℂ) • g
  simpa only [Complex.real_smul, mul_one, one_smul] using (smul_assoc (p k) (1 : ℂ) g).symm

private theorem hasDerivWithinAt_periodicBandReal {J : Set ℝ} {t : ℝ} (O : Finset WaveVector)
    {p : ℝ → WaveVector → ℝ} {p' : WaveVector → ℝ}
    (hp : ∀ k ∈ O, HasDerivWithinAt (fun q => p q k) (p' k) J t) :
    HasDerivWithinAt (fun q => periodicBandReal O (p q)) (periodicBandReal O p') J t := by
  unfold periodicBandReal
  exact HasDerivWithinAt.fun_sum fun k hk => (hp k hk).smul_const (𝕜' := ℝ)
    (((periodicModeFunctional k).smulRight (UnitAddTorus.mFourierBasis k)).restrictScalars ℝ :
      PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)

/-- The core stages as real-linear maps, so that their time derivative can
    be composed with the real time derivative of the Fourier state. -/
noncomputable def periodicCoreSignalFilter (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2 :=
  (periodicBandReal O p₂).comp (Q.comp (C.comp (periodicBandReal O p₀)))

theorem periodicCoreSignalFilter_apply (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (f : PeriodicSignalL2) :
    periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ) f =
      periodicCoreOperator O p₀ p₂ Q C f := by
  simp only [periodicCoreSignalFilter, periodicCoreOperator, ContinuousLinearMap.comp_apply,
    periodicBandReal_apply, periodicFourierBandCLM_apply]
  rfl

/-- The real core stages obey the same multiplier estimate when a time
    derivative replaces one of the signal operators by a real-linear map. -/
theorem norm_periodicCoreSignalFilter_le (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) {B₀ B₂ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₂ : 0 ≤ B₂) (hp₀ : ∀ k ∈ O, |p₀ k| ≤ B₀) (hp₂ : ∀ k ∈ O, |p₂ k| ≤ B₂) :
    ‖periodicCoreSignalFilter O p₀ p₂ Q C‖ ≤ B₂ * (‖Q‖ * (‖C‖ * B₀)) := by
  have hband (p : WaveVector → ℝ) {B : ℝ} (hB : 0 ≤ B) (hp : ∀ k ∈ O, |p k| ≤ B) :
      ‖periodicBandReal O p‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro f
    rw [periodicBandReal_apply, ← periodicFourierBandCLM_apply]
    exact ((periodicFourierBandCLM O p).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_periodicFourierBandCLM_le O p hB hp) (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖periodicBandReal O p₂ (Q (C (periodicBandReal O p₀ f)))‖ ≤ _
  calc
    _ ≤ B₂ * ‖Q (C (periodicBandReal O p₀ f))‖ := ((periodicBandReal O p₂).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hband p₂ hB₂ hp₂) (norm_nonneg _))
    _ ≤ B₂ * (‖Q‖ * (‖C‖ * (B₀ * ‖f‖))) := by
      exact mul_le_mul_of_nonneg_left ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((periodicBandReal O p₀).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (hband p₀ hB₀ hp₀) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))) hB₂
    _ = _ := by simp only [mul_assoc]

theorem hasDerivWithinAt_periodicCoreSignalFilter {J : Set ℝ} {t : ℝ} (O : Finset WaveVector)
    {p₀ p₂ : ℝ → WaveVector → ℝ} {p'₀ p'₂ : WaveVector → ℝ}
    {Q C : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2} {Q' C' : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2}
    (h₀ : ∀ k ∈ O, HasDerivWithinAt (fun q => p₀ q k) (p'₀ k) J t)
    (h₂ : ∀ k ∈ O, HasDerivWithinAt (fun q => p₂ q k) (p'₂ k) J t)
    (hQ : HasDerivWithinAt Q Q' J t) (hC : HasDerivWithinAt C C' J t) :
    HasDerivWithinAt (fun q => periodicCoreSignalFilter O (p₀ q) (p₂ q) (Q q) (C q))
      (periodicCoreSignalFilter O (p₀ t) p'₂ (Q t) (C t) + periodicCoreSignalFilter O (p₀ t) (p₂ t) Q' (C t) +
        periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q t) C' + periodicCoreSignalFilter O p'₀ (p₂ t) (Q t) (C t)) J t := by
  have h := (hasDerivWithinAt_periodicBandReal O h₂).clm_comp
    (hQ.clm_comp (hC.clm_comp (hasDerivWithinAt_periodicBandReal O h₀)))
  refine h.congr_deriv ?_
  ext1 f
  simp only [periodicCoreSignalFilter, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add]
  abel

private noncomputable def periodicSectionSynthesis (O : Finset WaveVector) (i : Fin 3) :
    ModeState O →L[ℝ] PeriodicSignalL2 :=
  ∑ k ∈ O.attach,
    let eval : ModeState O →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {n // n ∈ O} => ComplexVelocity) k)
    eval.smulRight (UnitAddTorus.mFourierBasis k.1)

private theorem periodicSectionSynthesis_apply (O : Finset WaveVector) (i : Fin 3) (a : ModeState O) :
    periodicSectionSynthesis O i a = periodicModeSynthesis O (fun k => modeValue O a k i) := by
  simp only [periodicSectionSynthesis, periodicModeSynthesis, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [← Finset.sum_attach O]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (fun x : ComplexVelocity => x i • UnitAddTorus.mFourierBasis k.1) (modeValue_of_mem (a := a) k.2).symm

private noncomputable def periodicSectionRead (O : Finset WaveVector) (i : Fin 3) :
    PeriodicSignalL2 →L[ℝ] ModeState O :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun j =>
    if j = i then periodicModeRealFunctional k.1 else 0

/-- Apply a signal filter to each component and then project the output
    modes onto the solenoidal subspace. -/
noncomputable def periodicCoreModeFilter (O : Finset WaveVector) (G : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) :
    ModeState O →L[ℝ] ModeState O :=
  let L : ModeState O →L[ℝ] ModeState O := ContinuousLinearMap.pi fun k =>
    (lerayModeCLM k.1).comp (ContinuousLinearMap.proj k)
  L.comp (∑ i : Fin 3, (periodicSectionRead O i).comp (G.comp (periodicSectionSynthesis O i)))

theorem periodicCoreModeFilter_apply (O : Finset WaveVector) (G : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (a : ModeState O) (k : {n // n ∈ O}) :
    periodicCoreModeFilter O G a k = lerayMode k.1
      (fun i => periodicModeFunctional k.1 (G (periodicModeSynthesis O (fun n => modeValue O a n i)))) := by
  simp only [periodicCoreModeFilter, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, lerayModeCLM_apply, ContinuousLinearMap.sum_apply]
  congr 1
  funext j
  simp only [Finset.sum_apply, periodicSectionRead, ContinuousLinearMap.pi_apply, periodicSectionSynthesis_apply]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
    rfl
  · intro i _ hi
    rw [if_neg (Ne.symm hi), ContinuousLinearMap.zero_apply]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem hasDerivWithinAt_periodicCoreModeFilter {J : Set ℝ} {t : ℝ} (O : Finset WaveVector)
    {G : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2} {G' : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2}
    (hG : HasDerivWithinAt G G' J t) :
    HasDerivWithinAt (fun q => periodicCoreModeFilter O (G q)) (periodicCoreModeFilter O G') J t := by
  let L : ModeState O →L[ℝ] ModeState O := ContinuousLinearMap.pi fun k =>
    (lerayModeCLM k.1).comp (ContinuousLinearMap.proj k)
  have hterm (i : Fin 3) :
      HasDerivWithinAt (fun q => (periodicSectionRead O i).comp ((G q).comp (periodicSectionSynthesis O i)))
        ((periodicSectionRead O i).comp (G'.comp (periodicSectionSynthesis O i))) J t := by
    simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add] using
      (hasDerivWithinAt_const t J (periodicSectionRead O i)).clm_comp
        (hG.clm_comp (hasDerivWithinAt_const t J (periodicSectionSynthesis O i)))
  simpa only [periodicCoreModeFilter, L, ContinuousLinearMap.zero_comp, zero_add] using
    (hasDerivWithinAt_const t J L).clm_comp (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => hterm i)

theorem waveDot_periodicCoreModeFilter (O : Finset WaveVector) (G : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (x : ModeState O) (k : {n // n ∈ O}) : waveDot k.1 (periodicCoreModeFilter O G x k) = 0 := by
  rw [periodicCoreModeFilter_apply, waveDot_lerayMode]

/-- The internal projected convection of the localized velocity, with the
    output restricted to the section. The filter defect is in the registry. -/
noncomputable def periodicCoreQuadraticModes {O : Finset WaveVector} (scale : ℝ)
    (P : ModeState O →L[ℝ] ModeState O) (c : WaveVector → ComplexVelocity) : ModeState O :=
  let v := modeValue O (P (fun k => c k))
  Neg.neg (scale⁻¹ ^ 2 • sectionProjectedConvection O v v)

/-- The residuals of the finite physical section in equation order.
    These are the moving filter, the diffusion commutator, the difference
    between filtered and unfiltered internal convection, the three in-band
    complement interactions, and the two exterior interactions. -/
noncomputable def periodicCoreResidualModes {O : Finset WaveVector} (ν scale : ℝ)
    (P P' : ModeState O →L[ℝ] ModeState O) (c : WaveVector → ComplexVelocity) : Fin 8 → ModeState O :=
  let x : ModeState O := fun k => c k
  let y := P x
  let w := modeValue O x
  let v := modeValue O y
  let d := w - v
  let e := c - w
  let σ := scale⁻¹ ^ 2
  let B := sectionProjectedConvection O
  let D := sectionViscousModes (O := O) ν
  ![P' x, σ • (D y - P (D x)), σ • (B v v - P (B v v)), -(σ • P (B d v)), -(σ • P (B v d)),
    -(σ • P (B d d)), -(σ • P (B e c)), -(σ • P (B w e))]

/-- The actual four-stage periodic core, with an outer Leray projection,
    satisfies the finite-section equation on every regular closed interval. -/
theorem SolvesOn.hasDerivWithinAt_periodic_core_equation {T ν scale origin r s τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hτ : τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s))
    (O : Finset WaveVector) (p₀ p₂ : ℝ → WaveVector → ℝ) (p'₀ p'₂ : WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) (Q' C' : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let G (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q t) (C t)
    let G' := periodicCoreSignalFilter O (p₀ τ) p'₂ (Q τ) (C τ) + periodicCoreSignalFilter O (p₀ τ) (p₂ τ) Q' (C τ) +
      periodicCoreSignalFilter O (p₀ τ) (p₂ τ) (Q τ) C' + periodicCoreSignalFilter O p'₀ (p₂ τ) (Q τ) (C τ)
    let P (t : ℝ) := periodicCoreModeFilter O (G t)
    let P' := periodicCoreModeFilter O G'
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let y (t : ℝ) := P t (fun k => c t k)
    (∀ k ∈ O, HasDerivWithinAt (fun q => p₀ q k) (p'₀ k) J τ) →
    (∀ k ∈ O, HasDerivWithinAt (fun q => p₂ q k) (p'₂ k) J τ) →
    HasDerivWithinAt Q Q' J τ → HasDerivWithinAt C C' J τ →
    HasDerivWithinAt y (-(scale⁻¹ ^ 2 • sectionViscousModes ν (y τ)) +
      (periodicCoreQuadraticModes scale (P τ) (c τ) + ∑ j, periodicCoreResidualModes ν scale (P τ) P' (c τ) j)) J τ := by
  intro J G G' P P' c y h₀ h₂ hQ hC
  have hG : HasDerivWithinAt G G' J τ := hasDerivWithinAt_periodicCoreSignalFilter O h₀ h₂ hQ hC
  have hP : HasDerivWithinAt P P' J τ := hasDerivWithinAt_periodicCoreModeFilter O hG
  have h := hu.hasDerivWithinAt_periodic_filtered_core hν hscale hr hs hτ O P P' hP
  refine h.congr_deriv ?_
  simp only [periodicCoreQuadraticModes, periodicCoreResidualModes, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  module

end NavierStokes
