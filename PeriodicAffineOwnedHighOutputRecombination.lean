import PeriodicAffineLowOutputDebit

open Filter MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- Reanalysis of the complementary receiver uses exactly the modes
    above the output cutoff, with no change to the original receiver. -/
theorem periodicSolenoidalSectionSignal_retainedHighOutput_eq
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (P : ℝ) (v : WaveVector → ComplexVelocity) (i : Fin 3) :
    let H := E.filter (fun q => P < frequencyMagnitude q)
    let full (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    let high := full - affineRetainedLowOutputReceiver E P v
    periodicSolenoidalSectionSignal E hE₀ high i =
      periodicSolenoidalSectionSignal H (fun h => hE₀ (Finset.filter_subset _ _ h)) v i := by
  intro H full high
  have hHE : H ⊆ E := Finset.filter_subset _ _
  have hH₀ : (0 : WaveVector) ∉ H := fun h => hE₀ (hHE h)
  have hzero (q : WaveVector) (hq : q ∉ H) : high q = 0 := by
    by_cases he : q ∈ E
    · have hle : frequencyMagnitude q ≤ P :=
        le_of_not_gt (fun hc => hq (Finset.mem_filter.mpr ⟨he, hc⟩))
      have hcut : q ∈ E ∧ frequencyMagnitude q ≤ P := ⟨he, hle⟩
      simp only [high, Pi.sub_apply, full, affineRetainedLowOutputReceiver, if_pos hcut, if_pos he, sub_self]
    · have hcut : ¬ (q ∈ E ∧ frequencyMagnitude q ≤ P) := fun h => he h.1
      simp only [high, Pi.sub_apply, full, affineRetainedLowOutputReceiver, if_neg hcut, if_neg he, sub_self]
  rw [periodicSolenoidalSectionSignal_eq_on_support hH₀ hE₀ hHE high hzero i]
  apply Subtype.ext
  change periodicModeSynthesis H (fun q => lerayMode q (high q) i) =
    periodicModeSynthesis H (fun q => lerayMode q (v q) i)
  unfold periodicModeSynthesis
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨he, hgt⟩ := Finset.mem_filter.mp hq
  have hcut : ¬ (q ∈ E ∧ frequencyMagnitude q ≤ P) := fun h => hgt.not_ge h.2
  simp only [high, Pi.sub_apply, full, affineRetainedLowOutputReceiver, if_pos he, if_neg hcut, sub_zero, lerayMode_idem]

/-- Removing the low receiver work preserves the signed analysis on the
    same shell list, with the complementary receiver as its third signal. -/
theorem periodicConvectionAnalysisSum_sub_lowOutput_eq_highOutput
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Finset ℕ)
    (hJ : PeriodicConvectionAnalysisExactOn E hE₀ J)
    (P : ℝ) (a b v : WaveVector → ComplexVelocity)
    (ha : ∀ q ∉ E, a q = 0) (hb : ∀ q ∉ E, b q = 0)
    (hSa : ∀ q, waveDot q (a q) = 0) (hSb : ∀ q, waveDot q (b q) = 0) :
    let full (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    let low := affineRetainedLowOutputReceiver E P v
    let high := full - low
    let analysis (w : WaveVector → ComplexVelocity) :=
      periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E hE₀ (![a, b, w] r)) (fun _ _ _ _ => 1)
    analysis full - periodicConvectionWork E a b low = analysis high := by
  intro full low high analysis
  have hF₀ (q : WaveVector) (hq : q ∉ E) : full q = 0 := if_neg hq
  have hL₀ (q : WaveVector) (hq : q ∉ E) : low q = 0 := if_neg (fun h => hq h.1)
  have hFS (q : WaveVector) : waveDot q (full q) = 0 := by
    by_cases hq : q ∈ E <;> simp [full, hq]
  have hLS (q : WaveVector) : waveDot q (low q) = 0 := by
    by_cases hq : q ∈ E ∧ frequencyMagnitude q ≤ P <;> simp [low, affineRetainedLowOutputReceiver, hq]
  have hWork (w : WaveVector → ComplexVelocity) (hW₀ : ∀ q ∉ E, w q = 0)
      (hWS : ∀ q, waveDot q (w q) = 0) :
      periodicConvectionWork E a b w = analysis w := by
    let C : Fin 3 → WaveVector → ComplexVelocity := ![a, b, w]
    have hC₀ (i : Fin 3) (q : WaveVector) (hq : q ∉ E) : C i q = 0 := by
      fin_cases i
      · exact ha q hq
      · exact hb q hq
      · exact hW₀ q hq
    have hCS (i : Fin 3) (q : WaveVector) : waveDot q (C i q) = 0 := by
      fin_cases i
      · exact hSa q
      · exact hSb q
      · exact hWS q
    exact hJ C hC₀ hCS
  have hH₀ (q : WaveVector) (hq : q ∉ E) : high q = 0 := by
    simp only [high, Pi.sub_apply, hF₀ q hq, hL₀ q hq, sub_self]
  have hHS (q : WaveVector) : waveDot q (high q) = 0 := by
    have hSub : waveDot q (full q - low q) = waveDot q (full q) - waveDot q (low q) := by
      simp only [waveDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [high, Pi.sub_apply, hSub, hFS q, hLS q, sub_self]
  rw [← hWork full hF₀ hFS, ← hWork high hH₀ hHS]
  exact (periodicConvectionWork_sub_receiver E a b full low).symm

set_option maxHeartbeats 4200000 in
/-- Subtract the low-output debit from the pressure-corrected physical
    work and retain the exact high-output analysis on the original owned
    interval, with the same clock, normalization factor, and shell list. -/
theorem owned_retained_highOutput_eq_integrated_analysisSum
    {s t k P : ℝ} (clock owning : ℝ → ℝ) (pressure : ℝ → ℂ)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Finset ℕ)
    (hJ : PeriodicConvectionAnalysisExactOn E hE₀ J)
    (a b v : ℝ → WaveVector → ComplexVelocity)
    (ha : ∀ τ ∈ Ioc s t, ∀ q ∉ E, a τ q = 0) (hb : ∀ τ ∈ Ioc s t, ∀ q ∉ E, b τ q = 0)
    (hSa : ∀ τ ∈ Ioc s t, ∀ q, waveDot q (a τ q) = 0)
    (hSb : ∀ τ ∈ Ioc s t, ∀ q, waveDot q (b τ q) = 0) :
    let I := Ioc s t
    let full (τ : ℝ) (q : WaveVector) := if q ∈ E then lerayMode q (v τ q) else 0
    let low (τ : ℝ) := affineRetainedLowOutputReceiver E P (v τ)
    let high (τ : ℝ) := full τ - low τ
    let analysis (w : ℝ → WaveVector → ComplexVelocity) (τ : ℝ) :=
      (periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E hE₀ (![a τ, b τ, w τ] r)) (fun _ _ _ _ => 1)).re
    let lowWork (τ : ℝ) := (periodicConvectionWork E (a τ) (b τ) (low τ)).re
    IntegrableOn (analysis full) I →
    IntegrableOn lowWork I →
    (∫ x in Ioc (clock s) (clock t), owning x) + k * (∫ τ in I, (pressure τ).re) =
      -(k * ∫ τ in I, analysis full τ) →
    IntegrableOn (analysis high) I ∧
      (∫ x in Ioc (clock s) (clock t), owning x) +
          k * ((∫ τ in I, (pressure τ).re) + ∫ τ in I, lowWork τ) =
        -(k * ∫ τ in I, analysis high τ) := by
  intro I full low high analysis lowWork hFull hLow hBalance
  have hpoint (τ : ℝ) (hτ : τ ∈ I) : analysis full τ - lowWork τ = analysis high τ := by
    have h := periodicConvectionAnalysisSum_sub_lowOutput_eq_highOutput E hE₀ J hJ P
      (a τ) (b τ) (v τ) (ha τ hτ) (hb τ hτ) (hSa τ hτ) (hSb τ hτ)
    exact congrArg Complex.re h
  have hHigh : IntegrableOn (analysis high) I := (hFull.sub hLow).congr (by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact hpoint τ hτ)
  have hSplit : (∫ τ in I, analysis full τ) - (∫ τ in I, lowWork τ) = ∫ τ in I, analysis high τ := by
    rw [← integral_sub hFull hLow]
    exact setIntegral_congr_fun measurableSet_Ioc hpoint
  refine ⟨hHigh, ?_⟩
  rw [← hSplit]
  linarith only [hBalance]

#print axioms periodicSolenoidalSectionSignal_retainedHighOutput_eq
#print axioms periodicConvectionAnalysisSum_sub_lowOutput_eq_highOutput
#print axioms owned_retained_highOutput_eq_integrated_analysisSum

end NavierStokes
