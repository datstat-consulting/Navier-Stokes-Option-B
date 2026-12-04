import PeriodicAffineOwnedHighOutputRecombination
import PeriodicAffineHighReceiverOutputMask

open Filter MeasureTheory Set

namespace NavierStokes

private theorem affineRetainedWeightedOutputReceiver_is_supported
    (E : Finset WaveVector) (w : WaveVector → ℂ) (v : WaveVector → ComplexVelocity)
    {q : WaveVector} (hq : q ∉ E) : affineRetainedWeightedOutputReceiver E w v q = 0 := if_neg hq

private theorem affineRetainedWeightedOutputReceiver_is_solenoidal
    (E : Finset WaveVector) (w : WaveVector → ℂ) (v : WaveVector → ComplexVelocity)
    (q : WaveVector) : waveDot q (affineRetainedWeightedOutputReceiver E w v q) = 0 := by
  classical
  by_cases hq : q ∈ E <;> simp [affineRetainedWeightedOutputReceiver, hq, waveDot_smul]

/-- The smooth high and low output gates split the exact signed work of
    any two inputs supported in the retained mode sets. -/
theorem periodicConvectionWork_sub_weightedLowOutput_eq_smoothHighOutput
    (E N K : Finset WaveVector) (a b v : WaveVector → ComplexVelocity) (wCover wLow : WaveVector → ℂ)
    (haN : ∀ q ∉ N, a q = 0) (hbK : ∀ q ∉ K, b q = 0)
    (hwCover : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → wCover (n + m) = 1) :
    let full (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    let low := affineRetainedWeightedOutputReceiver E wLow v
    let high := affineRetainedWeightedOutputReceiver E (wCover - wLow) v
    periodicConvectionWork E a b full - periodicConvectionWork E a b low = periodicConvectionWork E a b high := by
  classical
  intro full low high
  let cover := affineRetainedWeightedOutputReceiver E wCover v
  have hfull : full = affineRetainedWeightedOutputReceiver E (fun _ => 1) v := by
    funext q
    by_cases hq : q ∈ E <;> simp [full, affineRetainedWeightedOutputReceiver, hq]
  have hCoverEq : cover = fun q => wCover q • full q := by
    funext q
    by_cases hq : q ∈ E <;> simp [cover, full, affineRetainedWeightedOutputReceiver, hq]
  have hRaw (z : WaveVector → ComplexVelocity) (hz : ∀ q ∈ E, waveDot q (z q) = 0) :
      periodicConvectionWork E a b z = periodicRawConvectionWork E N a b z :=
    inner_periodicModeSynthesis_projectedConvection_eq_sum N E a b z haN hz
  have hSame : periodicConvectionWork E a b cover = periodicConvectionWork E a b full := by
    rw [hRaw cover (fun q _ => affineRetainedWeightedOutputReceiver_is_solenoidal E wCover v q),
      hRaw full (fun q _ => by rw [hfull]; exact affineRetainedWeightedOutputReceiver_is_solenoidal E (fun _ => 1) v q),
      hCoverEq]
    exact periodicRawConvectionWork_smul_receiver_eq_of_sum_modes E N K a b full hbK wCover hwCover
  have hSub : high = cover - low := by
    funext q
    by_cases hq : q ∈ E <;>
      simp [high, cover, low, affineRetainedWeightedOutputReceiver, hq, sub_smul]
  rw [← hSame, hSub, periodicConvectionWork_sub_receiver]

set_option maxHeartbeats 4500000 in
/-- The full smooth cover leaves the exact work unchanged, then the
    weighted low receiver is subtracted before reanalysis of the high
    receiver on the same shell list. -/
theorem periodicConvectionAnalysisSum_sub_weightedLowOutput_eq_smoothHighOutput
    (E N K : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Finset ℕ)
    (hJ : PeriodicConvectionAnalysisExactOn E hE₀ J)
    (a b v : WaveVector → ComplexVelocity) (wCover wLow : WaveVector → ℂ)
    (haN : ∀ q ∉ N, a q = 0) (hbK : ∀ q ∉ K, b q = 0)
    (haE : ∀ q ∉ E, a q = 0) (hbE : ∀ q ∉ E, b q = 0)
    (hSa : ∀ q, waveDot q (a q) = 0) (hSb : ∀ q, waveDot q (b q) = 0)
    (hwCover : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → wCover (n + m) = 1) :
    let full (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    let low := affineRetainedWeightedOutputReceiver E wLow v
    let high := affineRetainedWeightedOutputReceiver E (wCover - wLow) v
    let analysis (z : WaveVector → ComplexVelocity) :=
      periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E hE₀ (![a, b, z] r)) (fun _ _ _ _ => 1)
    analysis full - periodicConvectionWork E a b low = analysis high := by
  classical
  intro full low high analysis
  have hfull : full = affineRetainedWeightedOutputReceiver E (fun _ => 1) v := by
    funext q
    by_cases hq : q ∈ E <;> simp [full, affineRetainedWeightedOutputReceiver, hq]
  have hWork (w : WaveVector → ℂ) :
      periodicConvectionWork E a b (affineRetainedWeightedOutputReceiver E w v) =
        analysis (affineRetainedWeightedOutputReceiver E w v) := by
    let C : Fin 3 → WaveVector → ComplexVelocity := ![a, b, affineRetainedWeightedOutputReceiver E w v]
    have hC₀ (i : Fin 3) (q : WaveVector) (hq : q ∉ E) : C i q = 0 := by
      fin_cases i
      · exact haE q hq
      · exact hbE q hq
      · exact affineRetainedWeightedOutputReceiver_is_supported E w v hq
    have hCS (i : Fin 3) (q : WaveVector) : waveDot q (C i q) = 0 := by
      fin_cases i
      · exact hSa q
      · exact hSb q
      · exact affineRetainedWeightedOutputReceiver_is_solenoidal E w v q
    exact hJ C hC₀ hCS
  rw [show analysis full = periodicConvectionWork E a b full by rw [hfull, hWork],
    show analysis high = periodicConvectionWork E a b high from (hWork _).symm]
  exact periodicConvectionWork_sub_weightedLowOutput_eq_smoothHighOutput E N K a b v wCover wLow haN hbK hwCover

set_option maxHeartbeats 5100000 in
/-- The pressure-corrected physical work minus the low-output debit has
    an exact integrated representation using the smooth high receiver,
    on the original interval and shell list. -/
theorem owned_retained_smoothHighOutput_eq_integrated_analysisSum
    {s t k : ℝ} (clock owning : ℝ → ℝ) (pressure : ℝ → ℂ)
    (E N K : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Finset ℕ)
    (hJ : PeriodicConvectionAnalysisExactOn E hE₀ J)
    (a b v : ℝ → WaveVector → ComplexVelocity) (wCover wLow : WaveVector → ℂ)
    (haN : ∀ τ ∈ Ioc s t, ∀ q ∉ N, a τ q = 0) (hbK : ∀ τ ∈ Ioc s t, ∀ q ∉ K, b τ q = 0)
    (haE : ∀ τ ∈ Ioc s t, ∀ q ∉ E, a τ q = 0) (hbE : ∀ τ ∈ Ioc s t, ∀ q ∉ E, b τ q = 0)
    (hSa : ∀ τ ∈ Ioc s t, ∀ q, waveDot q (a τ q) = 0)
    (hSb : ∀ τ ∈ Ioc s t, ∀ q, waveDot q (b τ q) = 0)
    (hwCover : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → wCover (n + m) = 1) :
    let I := Ioc s t
    let full (τ : ℝ) (q : WaveVector) := if q ∈ E then lerayMode q (v τ q) else 0
    let low (τ : ℝ) := affineRetainedWeightedOutputReceiver E wLow (v τ)
    let high (τ : ℝ) := affineRetainedWeightedOutputReceiver E (wCover - wLow) (v τ)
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
  have hpoint (τ : ℝ) (hτ : τ ∈ I) : analysis full τ - lowWork τ = analysis high τ :=
    congrArg Complex.re (periodicConvectionAnalysisSum_sub_weightedLowOutput_eq_smoothHighOutput E N K hE₀
      J hJ (a τ) (b τ) (v τ) wCover wLow (haN τ hτ) (hbK τ hτ) (haE τ hτ) (hbE τ hτ)
      (hSa τ hτ) (hSb τ hτ) hwCover)
  have hHigh : IntegrableOn (analysis high) I := (hFull.sub hLow).congr (by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact hpoint τ hτ)
  have hSplit : (∫ τ in I, analysis full τ) - (∫ τ in I, lowWork τ) = ∫ τ in I, analysis high τ := by
    rw [← integral_sub hFull hLow]
    exact setIntegral_congr_fun measurableSet_Ioc hpoint
  refine ⟨hHigh, ?_⟩
  rw [← hSplit]
  linarith only [hBalance]

#print axioms periodicConvectionAnalysisSum_sub_weightedLowOutput_eq_smoothHighOutput
#print axioms owned_retained_smoothHighOutput_eq_integrated_analysisSum

end NavierStokes
