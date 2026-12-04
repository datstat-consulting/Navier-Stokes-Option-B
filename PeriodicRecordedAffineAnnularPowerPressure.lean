import PeriodicRecordedAffineAnnularPowerReplay
import PeriodicAffineHighReceiverPressure

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

/-- Pressure selected by the same two input cutoffs and exact output section
    as the owned raw high interaction. -/
noncomputable def affineAnnularPowerPressure (scale M R : ℝ) (O : Finset WaveVector)
    (e : Space ≃L[ℝ] Space) (center : Space) (θ : Space → Space) (c : WaveVector → ComplexVelocity) : ℂ :=
  let a := lowInputModes R (fun n => if M < frequencyMagnitude n then c n else 0)
  let b := lowInputModes R c
  (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ O, periodicSelectedPressureCoeff (annularCutoffModes R) a b q *
    affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (fun y => (spatialDivergence θ y : ℂ)) q)

private theorem periodicRawConvectionWork_eq_bandPairing_of_first_support
    (O D : Finset WaveVector) (a b v : WaveVector → ComplexVelocity)
    (ha : ∀ n ∉ D, a n = 0) :
    periodicRawConvectionWork O D a b v = periodicBandPairing O v (fullConvection a b) := by
  unfold periodicRawConvectionWork periodicBandPairing
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [fullConvection]
  rw [tsum_eq_sum (s := D) (fun l hl => by simp [convectionSummand, ha l hl])]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := D) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, convectionSummand]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [starRingEnd_apply]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
/-- The exact power-restricted source on the owned annulus has the Leray
    receiver used by signed sampled work after its selected pressure correction.
    Both input restrictions and the original cutoff receiver are preserved. -/
theorem SolvesOn.inner_annularPowerInput_add_pressure_eq_projectedWork
    {T ν t scale M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    (O : Finset WaveVector)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space} (hθ : ContDiff ℝ 1 θ) (hc : HasCompactSupport θ)
    {g : PhysicalPeriodicSource} (hg : AffineHighDerivativeSourceBundle scale e center θ {n | M < frequencyMagnitude n} g) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let first (n : WaveVector) := if M < frequencyMagnitude n then c n else 0
    let a := lowInputModes R first
    let b := lowInputModes R c
    let v := affineHighOutputReceiver scale e center θ
    let vP (q : WaveVector) := if q ∈ O then lerayMode q (v q) else 0
    let pressure := affineAnnularPowerPressure scale M R O e center θ c
    ⟪physicalAnnularOutputProjection O (physicalAnnularPowerInputProjection R g),
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ + pressure = -periodicConvectionWork O a b vP := by
  intro c first a b v vP pressure
  let D := annularCutoffModes R
  have ha (n : WaveVector) (hn : n ∉ D) : a n = 0 := by
    by_cases h₀ : n = 0
    · simp [a, lowInputModes, first, h₀, show c 0 = 0 from hmean]
    · have hF : ¬ frequencyMagnitude n ≤ R := fun h => hn (mem_annularCutoffModes.mpr ⟨h₀, h⟩)
      simp [a, lowInputModes, hF]
  let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
  have hRaw := hu.inner_annularPowerInput_affineHighSource_eq_retainedWork ht hmean O hθ hc hg (R := R)
  change ⟪physicalAnnularOutputProjection O (physicalAnnularPowerInputProjection R g),
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ = -periodicBandPairing O v (fullConvection a b) at hRaw
  have hSplit : periodicRawConvectionWork O D a b v =
      periodicConvectionWork O a b vP + periodicRawConvectionWork O D a b vL :=
    periodicRawConvectionWork_eq_projected_add_longitudinal O D a b v ha
  have hP : -periodicRawConvectionWork O D a b vL = -pressure :=
    neg_periodicRawConvectionWork_affineReceiver_longitudinal_eq_divergence O D a b scale e center hθ hc
  rw [hRaw, ← periodicRawConvectionWork_eq_bandPairing_of_first_support O D a b v ha,
    hSplit, neg_add, hP, add_assoc, neg_add_cancel, add_zero]

#print axioms SolvesOn.inner_annularPowerInput_add_pressure_eq_projectedWork

set_option maxHeartbeats 2200000 in
/-- Integrate the signed pressure-corrected equality on the interval ending
    at the same owned hit, using the original moving cutoff receiver. -/
theorem SolvesOn.integral_annularPowerInput_add_pressure_eq_projectedWork
    {T ν origin q t scale M R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (O : Finset WaveVector) (e : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (θ : ℝ → Space → Space) (g : ℝ → PhysicalPeriodicSource) :
    let clock := physicalTime scale origin
    MapsTo clock (Icc q t) (Ico 0 T) →
    (∀ τ ∈ Icc q t, ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ)) →
    (∀ τ ∈ Icc q t, AffineHighDerivativeSourceBundle scale (e τ) (center τ) (θ τ)
      {n | M < frequencyMagnitude n} (g τ)) →
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let a (τ : ℝ) := lowInputModes R (fun n => if M < frequencyMagnitude n then c τ n else 0)
    let b (τ : ℝ) := lowInputModes R (c τ)
    let v (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
    let vP (τ : ℝ) (n : WaveVector) := if n ∈ O then lerayMode n (v τ n) else 0
    let raw (τ : ℝ) := (⟪physicalAnnularOutputProjection O (physicalAnnularPowerInputProjection R (g τ)),
      normalizedFourierSourceAt hu zero_lt_one 0 (clock τ)⟫_ℂ).re
    let pressure (τ : ℝ) := (affineAnnularPowerPressure scale M R O (e τ) (center τ) (θ τ) (c τ)).re
    IntegrableOn raw (Ioc q t) → IntegrableOn pressure (Ioc q t) →
    ((∫ τ in Ioc q t, raw τ) + ∫ τ in Ioc q t, pressure τ) =
      -∫ τ in Ioc q t, (periodicConvectionWork O (a τ) (b τ) (vP τ)).re := by
  intro clock hTime hθ hBundle c a b v vP raw pressure hRaw hPressure
  rw [← integral_add hRaw hPressure, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := q) (b := t))] with τ hτ
  have hJ : τ ∈ Icc q t := Ioc_subset_Icc_self hτ
  have hz := (hu.velocityFourierCoeff_zero_eq_initial hν (hTime hJ)).trans hmean
  have h := hu.inner_annularPowerInput_add_pressure_eq_projectedWork (R := R) (hTime hJ) hz O
    (hθ τ hJ).1 (hθ τ hJ).2 (hBundle τ hJ)
  simpa only [Pi.add_apply, raw, pressure, Complex.add_re, Complex.neg_re] using congrArg Complex.re h

#print axioms SolvesOn.integral_annularPowerInput_add_pressure_eq_projectedWork

end NavierStokes
