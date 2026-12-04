import PeriodicAffineHighReceiverWork
import AffineOneForm

open MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace NavierStokes

private theorem spatialDivergence_eq_trace_fderiv {W : Space → Space}
    {x : Space} (hW : DifferentiableAt ℝ W x) :
    spatialDivergence W x = ∑ i : Fin 3, fderiv ℝ W x (basis i) i := by
  unfold spatialDivergence
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x hW.hasFDerivAt
  exact congrArg (fun A : Space →L[ℝ] ℝ => A (basis i)) h.fderiv

private theorem sum_affineHighDerivativeProfile_diagonal
    (scale : ℝ) (e : Space ≃L[ℝ] Space)
    {Ψ : Space → Space} (hΨ : Differentiable ℝ Ψ) (y : Space) :
    (∑ i : Fin 3, affineHighDerivativeProfile scale e Ψ i i y) =
      (↑(scale⁻¹ ^ 2) : ℂ) * (spatialDivergence Ψ y : ℂ) := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let A := fderiv ℝ Ψ y
  let g (x : Space) := e (Ψ (e.symm x))
  have hd₀ : HasFDerivAt Ψ A (e.symm (e y)) := by
    simpa only [e.symm_apply_apply] using (hΨ y).hasFDerivAt
  have hg : HasFDerivAt g
      (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)) (e y) :=
    e.toContinuousLinearMap.hasFDerivAt.comp (e y)
      (hd₀.comp (e y) e.symm.toContinuousLinearMap.hasFDerivAt)
  have hdiv := spatialDivergence_affine_vector hΨ e.symm 0 (e y)
  change spatialDivergence (fun x => e (Ψ (e.symm x + 0))) (e y) =
    spatialDivergence Ψ (e.symm (e y) + 0) at hdiv
  simp only [add_zero, e.symm_apply_apply] at hdiv
  change spatialDivergence g (e y) = _ at hdiv
  rw [spatialDivergence_eq_trace_fderiv hg.differentiableAt, hg.fderiv] at hdiv
  change (∑ i : Fin 3, e (A (e.symm (basis i))) i) = _ at hdiv
  have hD (i : Fin 3) : affineHighDerivativeProfile scale e Ψ i i y =
      (↑(scale⁻¹ ^ 2) : ℂ) * (e (A (e.symm (basis i))) i : ℂ) := by
    let v := A (scale⁻¹ • e.symm (basis i))
    change (dotVelocity v (spatialTranspose B (basis i)) : ℂ) = _
    rw [show dotVelocity v (spatialTranspose B (basis i)) =
        dotVelocity (spatialTranspose B (basis i)) v by simp only [dotVelocity, mul_comm],
      dotVelocity_spatialTranspose]
    have hBasis : dotVelocity (basis i) (B v) = B v i := by
      simp [dotVelocity, basis, Pi.single_apply, Finset.sum_ite_eq']
    rw [hBasis, ← Complex.ofReal_mul]
    congr 1
    change (scale⁻¹ • e (A (scale⁻¹ • e.symm (basis i)))) i =
      scale⁻¹ ^ 2 * e (A (e.symm (basis i))) i
    rw [map_smul, map_smul, smul_smul, ← pow_two]
    rfl
  simp only [hD, ← Finset.mul_sum, ← Complex.ofReal_sum, hdiv]

set_option maxHeartbeats 2400000 in
/-- The longitudinal multiplier of the receiver equals the Fourier sample
    of the divergence of the actual chart test. -/
theorem affineHighOutputReceiver_waveDot_eq_divergence
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) (q : WaveVector) :
    -frequencyUnit * conj (waveDot q (affineHighOutputReceiver scale e center Ψ q)) =
      (↑(scale⁻¹ ^ 2) : ℂ) * affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
        (fun y => (spatialDivergence Ψ y : ℂ)) q := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let v := affineHighOutputReceiver scale e center Ψ q
  let F (i : Fin 3) := affineHighDerivativeProfile scale e Ψ i i
  let g (y : Space) := modeCharacter q (B y + center)
  have hI (i : Fin 3) : Integrable (fun y => F i y * g y) := by
    have hF : Continuous (F i) := continuous_affineHighDerivativeProfile scale e hΨ i i
    have hFc : HasCompactSupport (F i) := hc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_affineHighDerivativeProfile_subset scale e Ψ i i)
    have hg : Continuous g := (smooth_modeCharacter q).continuous.comp (B.continuous.add continuous_const)
    exact (hF.mul hg).integrable_of_hasCompactSupport hFc.mul_right
  calc
    _ = ∑ i : Fin 3, affineScalarFourierTest B center (F i) q := by
      simp only [waveDot, map_sum, map_mul, map_intCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        change -frequencyUnit * ((q i : ℂ) * star (v i)) =
          affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
            (affineHighDerivativeProfile scale e Ψ i i) q
        rw [affineScalarFourierTest_affineHighDerivativeProfile_eq_receiver scale e center hΨ hc]
        change -frequencyUnit * ((q i : ℂ) * star (v i)) = -(frequencyUnit * (q i : ℂ)) * star (v i)
        ring
    _ = ∫ y, (∑ i : Fin 3, F i y) * g y := by
      change (∑ i : Fin 3, ∫ y, F i y * g y) = _
      calc
        _ = ∫ y, ∑ i : Fin 3, F i y * g y := (integral_finset_sum _ (fun i _ => hI i)).symm
        _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => (Finset.sum_mul _ _ _).symm)
    _ = _ := by
      calc
        _ = ∫ y, (↑(scale⁻¹ ^ 2) : ℂ) * ((spatialDivergence Ψ y : ℂ) * g y) :=
          integral_congr_ae (Filter.Eventually.of_forall fun y => by
            change (∑ i : Fin 3, affineHighDerivativeProfile scale e Ψ i i y) * g y = _
            rw [sum_affineHighDerivativeProfile_diagonal scale e (hΨ.differentiable one_ne_zero), mul_assoc])
        _ = _ := integral_const_mul _ _

/-- Pressure coefficient of the two selected convection inputs, with zero
    mean. Both selectors are the ones in the corresponding convection work. -/
noncomputable def periodicSelectedPressureCoeff (N : Finset WaveVector)
    (a b : WaveVector → ComplexVelocity) (q : WaveVector) : ℂ :=
  -(∑ n ∈ N, waveDot q (a n) * waveDot q (b (q - n))) / (waveLengthSq q : ℂ)

/-- The selected coefficient is the standard pressure mode of the finite
    convection section. -/
theorem periodicSelectedPressureCoeff_eq_pressureMode
    (N : Finset WaveVector) (a b : WaveVector → ComplexVelocity) (ha : ∀ n ∉ N, a n = 0)
    (q : WaveVector) :
    periodicSelectedPressureCoeff N a b q = pressureMode q (fullConvection a b q) := by
  by_cases hq : q = 0
  · subst q
    simp [periodicSelectedPressureCoeff, pressureMode]
  have hsum : waveDot q (∑ n ∈ N, convectionSummand q a b n) =
      ∑ n ∈ N, waveDot q (a n) * waveDot q (b (q - n)) := by
    clear ha
    induction N using Finset.induction_on with
    | empty => simp
    | @insert n N hn ih =>
      rw [Finset.sum_insert hn, waveDot_add_value, ih, Finset.sum_insert hn]
      simp only [convectionSummand, waveDot_smul]
  have hf : frequencyUnit ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hq' : (waveLengthSq q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (waveLengthSq_pos hq).ne'
  unfold periodicSelectedPressureCoeff pressureMode fullConvection
  rw [tsum_eq_sum (s := N) (fun n hn => by simp [convectionSummand, ha n hn]), waveDot_smul, hsum]
  field_simp [hf, hq']

/-- The longitudinal part of the negative raw convection work is the
    pressure-gradient pairing for the same two input sections. -/
theorem neg_periodicRawConvectionWork_longitudinal_eq_pressure
    (E N : Finset WaveVector) (a b v : WaveVector → ComplexVelocity) :
    let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
    (-periodicRawConvectionWork E N a b vL =
      ∑ q ∈ E, (frequencyUnit * periodicSelectedPressureCoeff N a b q) *
        conj (waveDot q (v q))) := by
  intro vL
  unfold periodicRawConvectionWork
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  let d : ℂ := waveLengthSq q
  let c : ℂ := conj (waveDot q (v q)) / d
  have hv (n : WaveVector) :
      (∑ i : Fin 3, star (vL q i) * b (q - n) i) = c * waveDot q (b (q - n)) := by
    rw [waveDot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change conj (waveDot q (v q) / d * (q i : ℂ)) * b (q - n) i =
      c * ((q i : ℂ) * b (q - n) i)
    simp only [c, d, map_mul, map_div₀, Complex.conj_ofReal, map_intCast]
    ring
  simp_rw [hv]
  unfold periodicSelectedPressureCoeff
  change -(∑ n ∈ N, (frequencyUnit * waveDot q (a n)) * (c * waveDot q (b (q - n)))) =
    (frequencyUnit * (-(∑ n ∈ N, waveDot q (a n) * waveDot q (b (q - n))) / d)) *
      conj (waveDot q (v q))
  have hf :
      (∑ n ∈ N, (frequencyUnit * waveDot q (a n)) * (c * waveDot q (b (q - n)))) =
        (frequencyUnit * c) * ∑ n ∈ N, waveDot q (a n) * waveDot q (b (q - n)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hf]
  simp only [c, div_eq_mul_inv]
  ring

set_option maxHeartbeats 2700000 in
/-- The selected pressure gradient pairs against the divergence of the same
    compact receiver used by the high-convection source. -/
theorem neg_periodicRawConvectionWork_affineReceiver_longitudinal_eq_divergence
    (E N : Finset WaveVector) (a b : WaveVector → ComplexVelocity)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {θ : Space → Space} (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ) :
    let v := affineHighOutputReceiver scale e center θ
    let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
    (-periodicRawConvectionWork E N a b vL =
      -((↑(scale⁻¹ ^ 2) : ℂ) * ∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
          (fun y => (spatialDivergence θ y : ℂ)) q)) := by
  intro v vL
  rw [neg_periodicRawConvectionWork_longitudinal_eq_pressure E N a b v, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq := affineHighOutputReceiver_waveDot_eq_divergence scale e center hθ hcθ q
  have hq' := congrArg Neg.neg hq
  change -(-frequencyUnit * conj (waveDot q (v q))) = _ at hq'
  rw [neg_mul, neg_neg] at hq'
  calc
    _ = periodicSelectedPressureCoeff N a b q * (frequencyUnit * conj (waveDot q (v q))) := by ring
    _ = _ := by rw [hq']; ring

/-- The divergence of a cutoff solenoidal field is the derivative of the
    cutoff applied to the uncut field. -/
theorem spatialDivergence_cutoff_of_solenoidal {χ : Space → ℝ} {Ψ : Space → Space}
    {y : Space} (hχ : DifferentiableAt ℝ χ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (hdiv : spatialDivergence Ψ y = 0) :
    spatialDivergence (fun x => χ x • Ψ x) y = fderiv ℝ χ y (Ψ y) := by
  have hBasis : (∑ i : Fin 3, Ψ y i • basis i) = Ψ y := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  have hθd : DifferentiableAt ℝ (fun x => χ x • Ψ x) y := hχ.smul hΨ
  rw [spatialDivergence_eq_trace_fderiv hθd]
  simp_rw [fderiv_fun_smul hχ hΨ, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← spatialDivergence_eq_trace_fderiv hΨ,
    hdiv, mul_zero, zero_add]
  conv_rhs => rw [← hBasis]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

set_option maxHeartbeats 2700000 in
/-- For a compact cutoff of a solenoidal detector, the selected pressure
    pairing samples the cutoff derivative against the uncut detector. -/
theorem neg_periodicRawConvectionWork_cutoffReceiver_longitudinal_eq_cutoffDerivative
    (E N : Finset WaveVector) (a b : WaveVector → ComplexVelocity)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hdiv : ∀ y, spatialDivergence Ψ y = 0) :
    let v := affineHighOutputReceiver scale e center (fun y => χ y • Ψ y)
    let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
    (-periodicRawConvectionWork E N a b vL =
      -((↑(scale⁻¹ ^ 2) : ℂ) * ∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
          (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q)) := by
  intro v vL
  let θ (y : Space) := χ y • Ψ y
  have hθ : ContDiff ℝ 1 θ := hχ.smul hΨ
  have hcθ : HasCompactSupport θ := hc.of_isClosed_subset (isClosed_tsupport _) (closure_mono
    fun _ hx hzero => hx (show θ _ = 0 by simp [θ, hzero]))
  have hθdiv (y : Space) : spatialDivergence θ y = fderiv ℝ χ y (Ψ y) :=
    spatialDivergence_cutoff_of_solenoidal (hχ.differentiable one_ne_zero y)
      (hΨ.differentiable one_ne_zero y) (hdiv y)
  have h := neg_periodicRawConvectionWork_affineReceiver_longitudinal_eq_divergence
    E N a b scale e center hθ hcθ
  simp_rw [hθdiv] at h
  exact h

set_option maxHeartbeats 2200000 in
/-- Adding the selected pressure shell to the signed raw high work gives
    the projected high work, with both input selectors preserved. -/
theorem neg_periodicRawConvectionWork_cutoffReceiver_add_pressure_eq_projected
    (E N : Finset WaveVector) (a b : WaveVector → ComplexVelocity) (ha : ∀ n ∉ N, a n = 0)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hdiv : ∀ y, spatialDivergence Ψ y = 0) :
    let v := affineHighOutputReceiver scale e center (fun y => χ y • Ψ y)
    let vP (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    (-periodicRawConvectionWork E N a b v +
      (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
          (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q) =
      -periodicConvectionWork E a b vP) := by
  intro v vP
  let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
  let P := (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
    affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
      (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q)
  have hsplit : periodicRawConvectionWork E N a b v =
      periodicConvectionWork E a b vP + periodicRawConvectionWork E N a b vL :=
    periodicRawConvectionWork_eq_projected_add_longitudinal E N a b v ha
  have hpressure : -periodicRawConvectionWork E N a b vL = -P :=
    neg_periodicRawConvectionWork_cutoffReceiver_longitudinal_eq_cutoffDerivative E N a b
      scale e center hχ hc hΨ hdiv
  change -periodicRawConvectionWork E N a b v + P = _
  rw [hsplit, neg_add, hpressure, add_assoc, neg_add_cancel, add_zero]

set_option maxHeartbeats 3200000 in
/-- Adding the pressure pairing of the selected inputs to the signed
    finite source work gives the three-packet form for its actual receiver. -/
theorem SolvesOn.exists_sum_inner_affineHighDerivativeKernel_add_pressure_eq_analysisSum
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {θ : Space → Space} (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ)
    (S : Set WaveVector) (E N K : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hNE : N ⊆ E) (hKE : K ⊆ E)
    (hN : ∀ n ∈ N, n ∈ S)
    (hSum : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → n + m ∈ E) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let a (n : WaveVector) := if n ∈ N then c n else 0
    let b (m : WaveVector) := if m ∈ K then c m else 0
    let v := affineHighOutputReceiver scale e center θ
    let vP (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    let C : Fin 3 → WaveVector → ComplexVelocity := ![a, b, vP]
    ∃ J : Finset ℕ,
      (∑ j : Fin 3, ∑ i : Fin 3,
        ⟪finitePeriodicSourceTest 1 ((N.product {j}).product (K.product {i}))
          (affineHighDerivativeKernel scale e center θ S j i),
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ) +
        (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
          affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
            (fun y => (spatialDivergence θ y : ℂ)) q) =
        -periodicDyadicConvectionAnalysisSum J
          (fun r => periodicSolenoidalSectionSignal E hE₀ (C r)) (fun _ _ _ _ => 1) := by
  classical
  intro c a b v vP C
  obtain ⟨J, hJ⟩ := hu.exists_sum_inner_affineHighDerivativeKernel_eq_analysisSum
    ht scale e center hθ hcθ S E N K hE₀ hNE hKE hN hSum
  let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
  let P := (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
    affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
      (fun y => (spatialDivergence θ y : ℂ)) q)
  have hpressure : -periodicRawConvectionWork E N a b vL = -P :=
    neg_periodicRawConvectionWork_affineReceiver_longitudinal_eq_divergence
      E N a b scale e center hθ hcθ
  refine ⟨J, ?_⟩
  change _ + P = _
  rw [hJ, neg_add, hpressure, add_assoc, neg_add_cancel, add_zero]

set_option maxHeartbeats 2200000 in
/-- One common shell list works for every slice with the same finite
    Fourier support, including when the affine frame and receiver vary. -/
theorem exists_periodicConvectionAnalysisSum_eq_affineWork_add_pressure
    (E N : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) :
    ∃ J : Finset ℕ, ∀ (a b : WaveVector → ComplexVelocity)
      (ha : ∀ n ∉ N, a n = 0)
      (haE : ∀ n ∉ E, a n = 0) (hbE : ∀ n ∉ E, b n = 0)
      (hsolA : ∀ n, waveDot n (a n) = 0) (hsolB : ∀ n, waveDot n (b n) = 0)
      (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
      {θ : Space → Space} (hθ : ContDiff ℝ 1 θ) (hcθ : HasCompactSupport θ),
      let v := affineHighOutputReceiver scale e center θ
      let vP (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
      let C : Fin 3 → WaveVector → ComplexVelocity := ![a, b, vP]
      (-periodicRawConvectionWork E N a b v +
        (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
          affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
            (fun y => (spatialDivergence θ y : ℂ)) q) =
        -periodicDyadicConvectionAnalysisSum J
          (fun r => periodicSolenoidalSectionSignal E hE₀ (C r)) (fun _ _ _ _ => 1)) := by
  classical
  obtain ⟨J, hJ⟩ := exists_periodicConvectionAnalysisSum_eq_work E hE₀
  refine ⟨J, ?_⟩
  intro a b ha haE hbE hsolA hsolB scale e center θ hθ hcθ v vP C
  have hsupport (r : Fin 3) (n : WaveVector) (hn : n ∉ E) : C r n = 0 := by
    fin_cases r
    · exact haE n hn
    · exact hbE n hn
    · exact if_neg hn
  have hsol (r : Fin 3) (n : WaveVector) : waveDot n (C r n) = 0 := by
    fin_cases r
    · exact hsolA n
    · exact hsolB n
    · change waveDot n (vP n) = 0
      by_cases hn : n ∈ E <;> simp [vP, hn]
  have hAnalysis := hJ C hsupport hsol
  change periodicConvectionWork E a b vP = _ at hAnalysis
  let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
  let P := (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
    affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
      (fun y => (spatialDivergence θ y : ℂ)) q)
  have hsplit : periodicRawConvectionWork E N a b v =
      periodicConvectionWork E a b vP + periodicRawConvectionWork E N a b vL :=
    periodicRawConvectionWork_eq_projected_add_longitudinal E N a b v ha
  have hpressure : -periodicRawConvectionWork E N a b vL = -P :=
    neg_periodicRawConvectionWork_affineReceiver_longitudinal_eq_divergence
      E N a b scale e center hθ hcθ
  change -periodicRawConvectionWork E N a b v + P = _
  rw [hsplit, neg_add, hpressure, add_assoc, neg_add_cancel, add_zero, hAnalysis]

end NavierStokes
