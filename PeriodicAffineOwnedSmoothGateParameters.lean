import PeriodicAffineSmoothHighDebitAllocation
import PeriodicAffineScaledCutoffChartEnergy

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- Choose the cutoff and dyadic ratios for the actual projected adjoint
    from one band and one normalized budget. The chart caps hold for every
    receiver in the band and the three debits fit the signed half-charge. -/
theorem exists_owned_scaledCutoff_smoothHigh_parameters
    {K : Set V} (hK : IsCompact K) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχb : ∀ y, |χ y| ≤ 1)
    {Ef ν charge amp budget θ : ℝ} (hEf : 0 ≤ Ef) (hν : 0 < ν)
    (hCharge : 0 < charge) (hAmp : 0 ≤ amp) (hBudget : 0 ≤ budget) (hθ : θ < 1) :
    ∃ B₀ ≥ (0 : ℝ), ∃ B₁ ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ),
      ∃ A ≥ (1 : ℝ), ∃ m > (0 : ℝ), ∃ radius ≥ (1 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ Λ ≥ (1 : ℝ),
      let C₁ := 81 * (180 * (3 * ‖spatialTranspose‖ * Ef ^ 2) ^ 2) * B₁
      let C₂ := 58320 * B₀
      let Bl := Real.sqrt B₀ * amp
      let Bp := (D * amp) / radius
      (∀ {root scale dissipation : ℝ}, root ≤ scale → Λ ≤ scale →
        0 ≤ dissipation → scale * dissipation ≤ budget →
        let M := m * scale
        let P := ρ * scale
        let input := (scale * amp * (Real.sqrt (C₁ / A) + Real.sqrt (4 * M / scale * C₂))) * dissipation
        let pressure := (9 * (scale * Real.sqrt scale) * Real.sqrt (20 / M) * Bp) * dissipation
        let low := (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * Bl * Real.sqrt scale) * dissipation
        1 ≤ M ∧ scale ^ θ ≤ M ∧ RecurrentBlockBandExit.heatInputFloor root ≤ M / 16 ∧
        4 * M ≤ A * scale ∧ 1 ≤ P ∧ scale ^ θ ≤ min (P / 8) (32 * (A * scale)) ∧
          input + pressure + low ≤ ν * (charge / 2)) ∧
      (∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ Ef →
        ∀ (z : AffinePacketVectorL2), z ∈ packetFourierBand K → ‖z‖ ≤ amp →
        ∀ (Φ : V → C³), Continuous Φ →
        Φ =ᵐ[(volume : Measure V)] (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z : V → C³) →
        let Ψ (y : Space) := complexPacketRealVelocity (Φ (chart.symm y))
        let cutoff := scaledCutoff radius χ
        let Θ (y : Space) := cutoff y • Ψ y
        ContDiff ℝ 1 Θ ∧ HasCompactSupport Θ ∧
        (∑ i : Fin 3, ∫ y, |e (Θ y) i| ^ 2) ≤ B₀ * ‖z‖ ^ 2 ∧
        (∫ y, ‖fderiv ℝ Θ y‖ ^ 2) ≤ B₁ * ‖z‖ ^ 2 ∧
        Real.sqrt (∑ i : Fin 3, ∫ y, |e (Θ y) i| ^ 2) ≤ Bl ∧
        Real.sqrt (∫ y, |fderiv ℝ cutoff y (Ψ y)| ^ 2) ≤ Bp) := by
  obtain ⟨B₀, hB₀, B₁, hB₁, D, hD, hCaps⟩ :=
    exists_scaledCutoffProjectedAdjoint_chart_and_derivative_caps hK hχ hχc hχb hEf
  let C₁ := 81 * (180 * (3 * ‖spatialTranspose‖ * Ef ^ 2) ^ 2) * B₁
  let C₂ := 58320 * B₀
  let Bl := Real.sqrt B₀ * amp
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := mul_nonneg (by norm_num) hB₀
  have hBl : 0 ≤ Bl := mul_nonneg (Real.sqrt_nonneg _) hAmp
  obtain ⟨A, hA, m, hm, radius, hRadius, ρ, hρ, Λ, hΛ, hAllocation⟩ :=
    exists_smoothHigh_prefix_debit_allocation hν hCharge hC₁ hC₂ hAmp
      (mul_nonneg hD hAmp) hBl hBudget hθ
  obtain ⟨Λbuffer, _, hBuffer⟩ :=
    RecurrentBlockBandExit.exists_proportionalInputCutoff_above_chart_and_rootFloor
      (m := ρ / 8) (div_pos hρ.1 (by norm_num)) hθ
  refine ⟨B₀, hB₀, B₁, hB₁, D, hD, A, hA, m, hm, radius, hRadius, ρ, hρ,
    max Λ Λbuffer, hΛ.trans (le_max_left _ _), ?_⟩
  intro C₁' C₂' Bl' Bp
  constructor
  · intro root scale dissipation hRoot hScale hDiss hBudget' M P input pressure low
    obtain ⟨hM, hChart, hFloor, hPlateau, hP, hDebit⟩ :=
      hAllocation hRoot ((le_max_left _ _).trans hScale) hDiss hBudget'
    have hLowBuffer : scale ^ θ ≤ P / 8 :=
      (hBuffer hRoot ((le_max_right _ _).trans hScale)).2.1.trans_eq (by dsimp only [P]; ring)
    have hHighBuffer : scale ^ θ ≤ 32 * (A * scale) :=
      hChart.trans (by linarith only [hM, hPlateau])
    exact ⟨hM, hChart, hFloor, hPlateau, hP, le_min hLowBuffer hHighBuffer, hDebit⟩
  intro e he z hz hNorm Φ hΦ hRep Ψ cutoff Θ
  obtain ⟨hsmooth, hcompact, hMass, hDerivative, hPressure⟩ := hCaps hRadius e he z hz Φ hΦ hRep
  refine ⟨hsmooth, hcompact, hMass, hDerivative, ?_, ?_⟩
  · refine (Real.sqrt_le_sqrt hMass).trans ?_
    rw [Real.sqrt_mul hB₀, Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)
  · have hRadiusPos : 0 < radius := zero_lt_one.trans_le hRadius
    exact hPressure.trans ((mul_le_mul_of_nonneg_left hNorm (div_nonneg hD hRadiusPos.le)).trans_eq (by
      dsimp only [Bp]
      ring))

end NavierStokes
