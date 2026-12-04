import PeriodicAffineOutputGatedReceiverWork
import PeriodicRecordedAffineAnnularBoundary
import PeriodicRecordedAffineWeightedAnnularMomentum

open MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- The actual affine receiver pairs with the real field synthesized on
    the prescribed output section, using the physical parabolic factor. -/
theorem integral_dotVelocity_periodicTerminalSectionRead_eq_bandPairing
    (O : Finset WaveVector) (c : WaveVector → ComplexVelocity)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {θ : Space → Space} (hθ : Continuous θ) (hθc : HasCompactSupport θ) :
    let B := scale⁻¹ • e.toContinuousLinearMap
    let σ := scale⁻¹ ^ 2
    (∫ y, dotVelocity (θ y)
        (spatialTranspose B (σ • periodicTerminalSectionRead O c (B y + center)))) =
      (periodicBandPairing O (affineHighOutputReceiver scale e center θ) c).re := by
  intro B σ
  let A (i : Fin 3) (y : Space) : ℂ := (B (θ y) i : ℝ)
  let K (q : WaveVector) (i : Fin 3) (y : Space) :=
    (c q i * (σ : ℂ)) * (A i y * modeCharacter q (B y + center))
  have hProfile (q : WaveVector) (i : Fin 3) :
      Integrable (fun y => A i y * modeCharacter q (B y + center)) := by
    let L : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp B)
    have hA : Continuous (A i) := L.continuous.comp hθ
    have hAc : HasCompactSupport (A i) := hθc.comp_left (map_zero L)
    have hChar : Continuous (fun y => modeCharacter q (B y + center)) :=
      (smooth_modeCharacter q).continuous.comp (B.continuous.add continuous_const)
    exact (hA.mul hChar).integrable_of_hasCompactSupport hAc.mul_right
  have hK (q : WaveVector) (i : Fin 3) : Integrable (K q i) :=
    (hProfile q i).const_mul _
  have hPoint (y : Space) :
      dotVelocity (θ y) (spatialTranspose B (σ • periodicTerminalSectionRead O c (B y + center))) =
        (∑ q ∈ O, ∑ i : Fin 3, K q i y).re := by
    let U := σ • periodicTerminalSectionRead O c (B y + center)
    change dotVelocity (θ y) (spatialTranspose B U) = _
    rw [show dotVelocity (θ y) (spatialTranspose B U) = dotVelocity (spatialTranspose B U) (θ y) by
      simp only [dotVelocity, mul_comm], dotVelocity_spatialTranspose]
    simp only [dotVelocity, U, Pi.smul_apply, smul_eq_mul, periodicTerminalSectionRead,
      scalarPolynomial, Complex.re_sum]
    rw [Finset.sum_comm (s := O)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hProduct : K q i y = (((σ * B (θ y) i : ℝ)) : ℂ) *
        (c q i * modeCharacter q (B y + center)) := by
      simp only [K, A, Complex.ofReal_mul]
      ring
    rw [hProduct]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  calc
    _ = ∫ y, (∑ q ∈ O, ∑ i : Fin 3, K q i y).re :=
      integral_congr_ae (Filter.Eventually.of_forall hPoint)
    _ = (∫ y, ∑ q ∈ O, ∑ i : Fin 3, K q i y).re :=
      (Complex.reCLM.integral_comp_comm
        (integrable_finset_sum O fun q _ => integrable_finset_sum Finset.univ fun i _ => hK q i))
    _ = _ := by
      apply congrArg Complex.re
      rw [integral_finset_sum O (fun q _ => integrable_finset_sum Finset.univ fun i _ => hK q i)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_finset_sum Finset.univ fun i _ => hK q i]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [K, affineHighOutputReceiver, starRingEnd_apply, star_star]
      calc
        (∫ y : Space, (c q i * (σ : ℂ)) * (A i y * modeCharacter q (B y + center))) =
            (c q i * (σ : ℂ)) * (∫ y : Space, A i y * modeCharacter q (B y + center)) :=
          integral_const_mul _ _
        _ = _ := by
          change c q i * (σ : ℂ) * affineScalarFourierTest B center (A i) q =
            (σ : ℂ) * affineScalarFourierTest B center (A i) q * c q i
          ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
/-- The original high-convection source with its weighted annular output
    is exactly the signed physical term in the weighted cutoff balance.
    The low advecting field is the one used by the first-input selector. -/
theorem SolvesOn.inner_weightedAnnularOutput_affineHighSource_re_eq_physical
    {T ν t scale M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    {g : PhysicalPeriodicSource}
    (hG : AffineHighDerivativeSourceBundle scale e center θ {n | M < frequencyMagnitude n} g)
    (O : Finset WaveVector) (v : WaveVector → ℝ) (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1)
    (hE : ∀ q ∉ O, v q = 0) :
    let w (x : Space) := u (x, t)
    let low := periodicLowFrequencyVelocity M w
    let B := scale⁻¹ • e.toContinuousLinearMap
    let C := fullConvection (velocityFourierCoeff w) (velocityFourierCoeff w) -
      fullConvection (velocityFourierCoeff low) (velocityFourierCoeff w)
    (⟪physicalSourceOutputRealMultiplier v hv g, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
      -(∫ y, dotVelocity (θ y)
        (spatialTranspose B (scale⁻¹ ^ 2 • periodicTerminalWeightedSectionRead O v C (B y + center)))) := by
  intro w low B C
  let c := velocityFourierCoeff w
  let a (n : WaveVector) := if M < frequencyMagnitude n then c n else 0
  let cLow := velocityFourierCoeff low
  have hreg := hu.smoothPeriodicSolenoidal_slice ht
  have hPair := hu.inner_outputGate_affineHighSource_eq_bandPairing ht hmean hθ hθc hG O v hv hE
  have ha : a = c - cLow := by
    funext n
    change (if M < frequencyMagnitude n then c n else 0) = c n - cLow n
    rw [show cLow n = _ from velocityFourierCoeff_periodicLowFrequencyVelocity hreg M n]
    change _ = c n - (if n ∈ annularCutoffModes M then c n else 0)
    by_cases hn : n = 0
    · simp [hn, show c 0 = 0 from hmean]
    · by_cases hHigh : M < frequencyMagnitude n
      · simp [hHigh, mem_annularCutoffModes, hn, hHigh.not_ge]
      · simp [hHigh, mem_annularCutoffModes, hn, le_of_not_gt hHigh]
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hreg 0
  have hcLow : Summable (fun n => ‖cLow n‖) := by
    apply hc.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [show cLow n = _ from velocityFourierCoeff_periodicLowFrequencyVelocity hreg M n]
    by_cases hn : n ∈ annularCutoffModes M <;> simp [c, w, hn]
  have hC : fullConvection a c = C := by
    funext q
    have hTerm (n : WaveVector) :
        convectionSummand q a c n = convectionSummand q c c n - convectionSummand q cLow c n := by
      simp only [ha, convectionSummand, Pi.sub_apply, waveDot_sub_value, sub_smul]
    change (frequencyUnit • ∑' n, convectionSummand q a c n) =
      (frequencyUnit • ∑' n, convectionSummand q c c n) - frequencyUnit • ∑' n, convectionSummand q cLow c n
    simp_rw [hTerm]
    rw [(summable_norm_convectionSummand hc hc q).of_norm.tsum_sub
      (summable_norm_convectionSummand hcLow hc q).of_norm, smul_sub]
  have hWork : periodicBandPairing O (fun q => (v q : ℂ) • affineHighOutputReceiver scale e center θ q) C =
      periodicBandPairing O (affineHighOutputReceiver scale e center θ) (fun q => (v q : ℂ) • C q) := by
    unfold periodicBandPairing
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  change ⟪physicalSourceOutputRealMultiplier v hv g, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
    -periodicBandPairing O (fun q => (v q : ℂ) • affineHighOutputReceiver scale e center θ q)
      (fullConvection a c) at hPair
  rw [hPair, hC, hWork, Complex.neg_re]
  exact congrArg Neg.neg
    (integral_dotVelocity_periodicTerminalSectionRead_eq_bandPairing O (fun q => (v q : ℂ) • C q)
      scale e center hθ.continuous hθc).symm

/-- The hard annular output is the weighted source with indicator weights. -/
theorem SolvesOn.inner_annularOutput_affineHighSource_re_eq_physical
    {T ν t scale M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    {g : PhysicalPeriodicSource}
    (hG : AffineHighDerivativeSourceBundle scale e center θ {n | M < frequencyMagnitude n} g)
    (O : Finset WaveVector) :
    let w (x : Space) := u (x, t)
    let low := periodicLowFrequencyVelocity M w
    let B := scale⁻¹ • e.toContinuousLinearMap
    let v (q : WaveVector) : ℝ := if q ∈ O then 1 else 0
    let hv : ∀ q, v q ∈ Icc (0 : ℝ) 1 := fun q => by
      by_cases hq : q ∈ O <;> simp [v, hq]
    let C := fullConvection (velocityFourierCoeff w) (velocityFourierCoeff w) -
      fullConvection (velocityFourierCoeff low) (velocityFourierCoeff w)
    (⟪physicalSourceOutputRealMultiplier v hv g, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
      -(∫ y, dotVelocity (θ y)
        (spatialTranspose B (scale⁻¹ ^ 2 • periodicTerminalSectionRead O C (B y + center)))) := by
  intro w low B v hv C
  have hSection (x : Space) : periodicTerminalWeightedSectionRead O v C x =
      periodicTerminalSectionRead O C x := by
    funext i
    unfold periodicTerminalWeightedSectionRead periodicTerminalSectionRead
    apply congrArg Complex.re
    apply Finset.sum_congr rfl
    intro q hq
    simp only [v, if_pos hq, Complex.ofReal_one, one_smul]
  have h := hu.inner_weightedAnnularOutput_affineHighSource_re_eq_physical
    ht hmean hθ hθc hG O v hv (fun q hq => if_neg hq)
  change (⟪physicalSourceOutputRealMultiplier v hv g, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
    -(∫ y, dotVelocity (θ y)
      (spatialTranspose B (scale⁻¹ ^ 2 • periodicTerminalWeightedSectionRead O v C (B y + center)))) at h
  simpa only [hSection] using h

#print axioms integral_dotVelocity_periodicTerminalSectionRead_eq_bandPairing
#print axioms SolvesOn.inner_weightedAnnularOutput_affineHighSource_re_eq_physical
#print axioms SolvesOn.inner_annularOutput_affineHighSource_re_eq_physical

end NavierStokes
