import PeriodicAffineCellWidthCutoff
import PeriodicRecordedAffineAnnularPowerPressureContinuity
import PeriodicRecordedAffineAnnularPowerPressureDebit

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- With physical-width localization, the actual longitudinal pressure
    correction on the owned receiver window is bounded by a fixed
    multiple of its physical dissipation. -/
theorem SolvesOn.exists_cellWidth_annularPowerPressure_debit
    {K : Set V} (hK : IsCompact K) {T ν lo B E : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hLo : 0 < lo) (hB : 1 ≤ B) (hE : 0 ≤ E)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∃ C ≥ (1 : ℝ), ∃ D ≥ (0 : ℝ),
    ∀ (scale : ℝˣ), C ≤ (scale : ℝ) → ∀ {q t origin M R amp : ℝ}, q ≤ t →
    let a := (scale : ℝ)
    let cut := scaledCutoff (a / C) χ
    let clock := physicalTime a origin
    let J := Icc q t
    MapsTo clock J (Ico 0 T) →
    ∀ (O : Finset WaveVector), (0 : WaveVector) ∉ O →
      (∀ n ∈ O, lo * a ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ B * a) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (cell : Space),
    ContinuousOn (fun τ => (F τ).toContinuousLinearMap) J → ContinuousOn center J →
    (∀ τ ∈ J, ‖(F τ).toContinuousLinearMap‖ ≤ E) →
    (∀ τ ∈ J, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1) →
    ∀ (z : ℝ → Packet) (Φ : V × ℝ → C³),
    (∀ τ ∈ J, z τ ∈ packetFourierBand K ∧ ‖z τ‖ ≤ amp) →
    ContinuousOn Φ (univ ×ˢ J) →
    (∀ τ ∈ J, (fun y => Φ (y, τ)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³)) →
    let θ (τ : ℝ) (y : Space) := cut y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    let P (τ : ℝ) := affineAnnularPowerPressure a M R O (F τ) (center τ) (θ τ)
      (velocityFourierCoeff (fun x => u (x, clock τ)))
    ν * |∫ τ in Ioc q t, (P τ).re| ≤
      D * amp * (dissipationMeasure T ν cell u (Ioc (clock q) (clock t))).toReal := by
  obtain ⟨C, hC, G, hG, hCut⟩ := exists_cellWidthCutoffProjectedAdjoint_cap hχ hχc hE
  let W := 9 * Real.sqrt ((5 * B) ^ 3) / lo ^ 2
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  refine ⟨C, hC, W * G, mul_nonneg hW hG, ?_⟩
  intro scale hscale q t origin M R amp hqt a cut clock J hTime O hO₀ hO F center cell
    hF hCenter hFrame hDet z Φ hz hΦ hRep θ P
  obtain ⟨hχ₁, hχcomp, hCell, hDeriv⟩ := hCut a hscale
  have ha : 1 ≤ a := hC.trans hscale
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hBand (τ : ℝ) (hτ : τ ∈ J) := (hz τ hτ).1
  have hq : q ∈ J := ⟨le_rfl, hqt⟩
  have ht : t ∈ J := ⟨hqt, le_rfl⟩
  let Ψ (τ : ℝ) (y : Space) := complexPacketRealVelocity (Φ (chart.symm y, τ))
  have hIntegrable : IntegrableOn (fun τ => (P τ).re) (Ioc q t) :=
    hu.integrableOn_owned_annularPowerPressure (M := M) (R := R) hK hν hmean scale hq ht F hF
      center hCenter hTime z hBand Φ hΦ hRep hχ₁ hχcomp O
  have hPoint (τ : ℝ) (hτ : τ ∈ J) :
      Real.sqrt (∫ y, |fderiv ℝ cut y (Ψ τ y)| ^ 2) ≤ (G / a) * amp := by
    have hCont : Continuous (fun y => Φ (y, τ)) :=
      continuousOn_univ.mp (hΦ.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y _ => ⟨mem_univ y, hτ⟩))
    exact (hDeriv (z τ) (fun y => Φ (y, τ)) hCont (hRep τ hτ)).trans
      (mul_le_mul_of_nonneg_left (hz τ hτ).2 (div_nonneg hG ha₀.le))
  let corner (τ : ℝ) (i : Fin 3) := center τ i - 1 / 2
  have hDebit := hu.abs_integral_annularPowerPressure_le_dissipation (A := (G / a) * amp)
    (M := M) (R := R) hν hmean ha hqt hLo hB O hO₀ hO F center corner cell hχ₁ Ψ hTime hDet
    (hCell F center hFrame)
    (fun τ hτ => (contDiff_projectedCutoffAdjointSlice hK z hBand Φ hΦ hRep hτ).of_le (by simp))
    (fun τ hτ => spatialDivergence_projectedCutoffAdjointSlice_eq_zero hK z hBand Φ hΦ hRep hτ)
    hPoint hIntegrable
  refine hDebit.trans_eq ?_
  change W * (G / a * amp) * (a * _) = W * G * amp * _
  field_simp [ha₀.ne'] <;> rfl

#print axioms SolvesOn.exists_cellWidth_annularPowerPressure_debit

end NavierStokes
