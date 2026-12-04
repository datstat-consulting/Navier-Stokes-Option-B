import PeriodicRecordedAffineAnnularRetainedInputWork
import PeriodicAffineFilteredShellPressure

open Filter MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- Keeping the original section gate on the output removes the low
    dyadic multiplier whenever the low threshold lies below the annulus. -/
theorem periodicConvectionWork_annular_eq_clipped_smoothHigh
    (O E D : Finset WaveVector) (hOE : O ⊆ E) (cover : Finset ℤ) (P : ℝ)
    (hGap : ∀ q ∈ O, P < frequencyMagnitude q)
    (c v : WaveVector → ComplexVelocity) (hc : ∀ n ∉ D, c n = 0)
    (hCover : ∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → periodicDyadicOutputMultiplier cover (n + m) = 1) :
    let Jhigh := cover \ cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    let vO (q : WaveVector) := if q ∈ O then lerayMode q (v q) else 0
    periodicConvectionWork O c c vO =
      periodicConvectionWork E c c (fun q => periodicDyadicOutputMultiplier Jhigh q • vO q) := by
  intro Jhigh vO
  let Jlow := cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
  obtain ⟨hSplit, _, _, hLow, _⟩ := periodicDyadicOutputMultiplier_split_collar cover P
  have hLowZero : affineRetainedWeightedOutputReceiver O (periodicDyadicOutputMultiplier Jlow) v = 0 := by
    funext q
    by_cases hq : q ∈ O
    · have hzero : periodicDyadicOutputMultiplier Jlow q = 0 := hLow q (hGap q hq)
      simp [affineRetainedWeightedOutputReceiver, hq, hzero]
    · simp [affineRetainedWeightedOutputReceiver, hq]
  let w := periodicDyadicOutputMultiplier Jhigh
  have hMask : affineRetainedWeightedOutputReceiver O w v = fun q => w q • vO q := by
    funext q
    by_cases hq : q ∈ O <;> simp [affineRetainedWeightedOutputReceiver, vO, hq]
  have hWorkZero : periodicConvectionWork O c c (0 : WaveVector → ComplexVelocity) = 0 := by
    simp [periodicConvectionWork, periodicModeSynthesis]
  have hWork := periodicConvectionWork_sub_weightedLowOutput_eq_smoothHighOutput O D D c c v
    (periodicDyadicOutputMultiplier cover) (periodicDyadicOutputMultiplier Jlow) hc hc hCover
  change periodicConvectionWork O c c vO -
      periodicConvectionWork O c c (affineRetainedWeightedOutputReceiver O (periodicDyadicOutputMultiplier Jlow) v) =
    periodicConvectionWork O c c (affineRetainedWeightedOutputReceiver O
      (periodicDyadicOutputMultiplier cover - periodicDyadicOutputMultiplier Jlow) v) at hWork
  have hGate : periodicDyadicOutputMultiplier cover - periodicDyadicOutputMultiplier Jlow = w := hSplit
  rw [hGate, hMask, hLowZero, hWorkZero, sub_zero] at hWork
  rw [hWork]
  exact (periodicConvectionWork_eq_on_test_support hOE c c _ (fun q hq => by simp [vO, hq])).symm

/-- The same annular section gate may be applied to the Leray receiver
    before sampled analysis. -/
theorem periodicPressureSectionGate_smul_lerayMode
    (O : Finset WaveVector) (v : WaveVector → ComplexVelocity) (q : WaveVector) :
    (periodicPressureSectionGate O q : ℂ) • lerayMode q (v q) =
      if q ∈ O then lerayMode q (v q) else 0 := by
  by_cases hq : q ∈ O <;> simp [periodicPressureSectionGate, hq]

/-- On the original annulus, the exact signed high work requires only
    the input and pressure debits on the owned interval. -/
theorem retained_annular_clipped_smoothHigh_halfCharge
    {ν s t k charge original retained pressure inputDebit pressureDebit : ℝ}
    (hν : 0 < ν) (hk : 0 < k)
    (O E D : Finset WaveVector) (hOE : O ⊆ E) (cover : Finset ℤ) (P : ℝ)
    (hGap : ∀ q ∈ O, P < frequencyMagnitude q)
    (c v : ℝ → WaveVector → ComplexVelocity) (hc : ∀ τ ∈ Ioc s t, ∀ n ∉ D, c τ n = 0)
    (hCover : ∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → periodicDyadicOutputMultiplier cover (n + m) = 1) :
    let Jhigh := cover \ cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    let vO (τ : ℝ) (q : WaveVector) := if q ∈ O then lerayMode q (v τ q) else 0
    let full (τ : ℝ) := (periodicConvectionWork O (c τ) (c τ) (vO τ)).re
    let high (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ)
      (fun q => periodicDyadicOutputMultiplier Jhigh q • vO τ q)).re
    IntegrableOn full (Ioc s t) →
    retained + k * pressure = -(k * ∫ τ in Ioc s t, full τ) →
    k * charge ≤ |original| → ν * |original - retained| ≤ k * inputDebit →
    ν * |pressure| ≤ pressureDebit → inputDebit + pressureDebit ≤ ν * (charge / 2) →
    IntegrableOn high (Ioc s t) ∧ charge / 2 ≤ |∫ τ in Ioc s t, high τ| := by
  intro Jhigh vO full high hFull hSigned hCharge hInput hPressure hBudget
  have hPoint (τ : ℝ) (hτ : τ ∈ Ioc s t) : full τ = high τ :=
    congrArg Complex.re (periodicConvectionWork_annular_eq_clipped_smoothHigh O E D hOE cover P
      hGap (c τ) (v τ) (hc τ hτ) hCover)
  have hHigh : IntegrableOn high (Ioc s t) := hFull.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hPoint τ hτ)
  rw [setIntegral_congr_fun measurableSet_Ioc hPoint] at hSigned
  exact ⟨hHigh, retained_smoothHigh_halfCharge_of_dissipation_debits hν hk (low := 0) (lowDebit := 0)
    (by simpa only [add_zero] using hSigned) hCharge hInput hPressure (by simp)
    (by simpa only [add_zero] using hBudget)⟩

#print axioms periodicConvectionWork_annular_eq_clipped_smoothHigh
#print axioms periodicPressureSectionGate_smul_lerayMode
#print axioms retained_annular_clipped_smoothHigh_halfCharge

end NavierStokes
