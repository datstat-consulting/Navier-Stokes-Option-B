import PeriodicAffineLowOutputDebitTime
import PeriodicAffineDyadicOutputGate
import PeriodicAffineSmoothPressureConvolutionDissipation

open MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 3000000 in
/-- The low part of the output cover pays directly with the dissipation
    on the original prefix, using the exact two gated velocities. -/
theorem SolvesOn.abs_integral_owned_smoothDyadicLow_le_dissipation
    {T ν r s origin scale M R P B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale)
    (hM : 0 < M) (hP : 1 ≤ P) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (θ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (hE : affineRetainedInputModes M (4 * R) ⊆ E) (Jinput Jcover : Finset ℤ)
    (hSupport : ∀ q, periodicDyadicOutputMultiplier Jinput q ≠ 0 →
      M < frequencyMagnitude q ∧ frequencyMagnitude q < 4 * R) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) J → ContinuousOn center J →
    ContinuousOn (fun q : ℝ × Space => θ q.1 q.2) (J ×ˢ univ) →
    (∀ τ ∈ J, ∀ y ∉ K, θ τ y = 0) →
    (∀ τ ∈ J, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, tsupport (θ τ) ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ J, Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B) →
    let Jlow := Jcover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    let c (τ : ℝ) (q : WaveVector) := periodicDyadicOutputMultiplier Jinput q •
      velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) q
    let v (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
    let low (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ)
      (affineRetainedWeightedOutputReceiver E (periodicDyadicOutputMultiplier Jlow) (v τ))).re
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    IntegrableOn low I ∧
      ν * |∫ τ in I, low τ| ≤ (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * B * Real.sqrt scale) *
        (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  classical
  intro J he hc hθ hzero hdet hCell hCap Jlow c v low I
  let D := affineRetainedInputModes M (4 * R)
  let part (τ : ℝ) (q : WaveVector) := if q ∈ D then c τ q else 0
  let work (τ : ℝ) := (periodicConvectionWork E (part τ) (part τ)
    (affineRetainedWeightedOutputReceiver E (periodicDyadicOutputMultiplier Jlow) (v τ))).re
  obtain ⟨_, hLowNorm, _, hLowSupport, _⟩ := periodicDyadicOutputMultiplier_split_collar Jcover P
  have h := hu.abs_integral_retained_affineWeightedInputsLowOutput_le_dissipation
    (origin := origin) hν hscale hM hP hr hrs hs e center corner cell θ K hK univ E hE₀ hE
    (periodicDyadicOutputMultiplier Jinput) (norm_periodicDyadicOutputMultiplier_le_one Jinput)
    (periodicDyadicOutputMultiplier Jlow) hLowNorm hLowSupport he hc hθ hzero hdet hCell hCap
  simp only [mem_univ, Finset.filter_true] at h
  change IntegrableOn work I ∧ ν * |∫ τ in I, work τ| ≤ _ at h
  have hOff (τ : ℝ) (q : WaveVector) (hq : q ∉ D) : c τ q = 0 := by
    have hw : periodicDyadicOutputMultiplier Jinput q = 0 := by
      by_contra hne
      exact hq ((mem_affineRetainedInputModes hM.le).mpr (hSupport q hne))
    simp only [c, hw, zero_smul]
  have hEq : work = low := by
    funext τ
    unfold work low part
    rw [periodicConvectionWork_restrict_supported_inputs_eq E D D _ _ _ (hOff τ) (hOff τ)]
  rwa [hEq] at h

set_option maxHeartbeats 3000000 in
/-- The pressure debit uses the identical retained input coefficients and
    compact cutoff-adjoint field as the signed high-work readout. -/
theorem SolvesOn.abs_integral_owned_smoothDyadicPressure_le_dissipation
    {K : Set V} (hK : IsCompact K) {T ν r s origin scale M R amp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hM : 1 ≤ M) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (z : ℝ → AffinePacketVectorL2) (Φ : V × ℝ → C³)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (E : Finset WaveVector) (Jinput : Finset ℤ)
    (hWeights : ∀ q, (periodicDyadicOutputMultiplier Jinput q).re ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ q, (periodicDyadicOutputMultiplier Jinput q).re ≠ 0 →
      M < frequencyMagnitude q ∧ frequencyMagnitude q < 4 * R) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) J → ContinuousOn center J →
    (∀ τ ∈ J, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, tsupport χ ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ J, z τ ∈ packetFourierBand K) → ContinuousOn Φ (univ ×ˢ J) →
    (∀ τ ∈ J, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³)) →
    let Ψ (τ : ℝ) (y : Space) := complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ J, Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ τ y)| ^ 2) ≤ amp) →
    let D := affineRetainedInputModes M (4 * R)
    let c (τ : ℝ) (q : WaveVector) := periodicDyadicOutputMultiplier Jinput q •
      velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) q
    let pressure (τ : ℝ) := (↑(scale⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff D (c τ) (c τ) q *
        affineScalarFourierTest (scale⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (fun y => χ y • Ψ τ y) y : ℂ)) q)
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    IntegrableOn (fun τ => (pressure τ).re) I ∧
      ν * |∫ τ in I, (pressure τ).re| ≤ (9 * (scale * Real.sqrt scale) * Real.sqrt (20 / M) * amp) *
        (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro J he hc hdet hCell hz hΦ hrep Ψ hAmp D c pressure I
  have h := hu.abs_integral_smoothInputPressure_cutoffProjectedAdjoint_le_dissipation_convolution
    hK (R := R) hν hscale hM hr hrs hs e center corner cell z Φ hχ hχc E
    (fun q => (periodicDyadicOutputMultiplier Jinput q).re) hWeights hSupport
    he hc hdet hCell hz hΦ hrep hAmp
  dsimp only at h
  simpa only [periodicDyadicOutputMultiplier_ofReal_re, pressure, c, Ψ, D, I] using h

end NavierStokes
