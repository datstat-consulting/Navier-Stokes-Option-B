import PeriodicCoreSource

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The exact two-input core transposition can be evaluated against the
    physical Fourier source at the same physical time. -/
theorem SolvesOn.real_inner_periodicCoreQuadraticModes_eq_physicalSource
    {T ν scale origin τ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (z : PeriodicCoreEnergySpace O) :
    let P := periodicCoreModeFilter O
      (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
    let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let G := periodicCoreConvectionSourceTest 1 O (periodicCoreComplexFilter O p₀ p₂ Q C)
      (periodicCoreSourceProfile O scale z)
    ⟪periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale P c), z⟫_ℝ =
      (⟪G, normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin τ)⟫_ℂ).re := by
  intro P c G
  let w (x : Space) := u (x, physicalTime scale origin τ)
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hscaled := inner_periodicCoreConvectionSourceTest_of_coreFilter hw.1 hw.2.1 hscale O hO p₀ p₂ Q C
    (periodicCoreSourceProfile O scale z) (fun k _ => waveDot_periodicCoreSourceProfile O scale z k)
  have h₁ := inner_periodicCoreConvectionSourceTest_of_coreFilter hw.1 hw.2.1 zero_lt_one O hO p₀ p₂ Q C
    (periodicCoreSourceProfile O scale z) (fun k _ => waveDot_periodicCoreSourceProfile O scale z k)
  have hpair :
      (⟪periodicCoreConvectionSourceTest scale O (periodicCoreComplexFilter O p₀ p₂ Q C)
          (periodicCoreSourceProfile O scale z), normalizedFourierSourceAt hu hscale origin τ⟫_ℂ).re =
        (⟪G, normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin τ)⟫_ℂ).re := by
    have ht₁ : physicalTime 1 0 (physicalTime scale origin τ) ∈ Ico 0 T := by simpa [physicalTime] using ht
    rw [normalizedFourierSourceAt, dif_pos ht, normalizedFourierSourceAt, dif_pos ht₁]
    have hraw := congrArg Complex.re (hscaled.trans h₁.symm)
    simpa only [G, physicalTime, inv_one, one_pow, one_mul, add_zero] using hraw
  exact (hu.real_inner_periodicCoreQuadraticModes_eq_source hscale ht O hO p₀ p₂ Q C z).trans hpair

/-- At physical Fourier normalization the two-input core test has the
    normalized adjoint bound divided by the root scale. -/
theorem norm_periodicCorePhysicalSourceTest_adjoint_le
    {scale ρ R : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 < R)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (hP : ‖P‖ ≤ 1)
    (z : PeriodicCoreEnergySpace O) :
    ‖periodicCoreConvectionSourceTest 1 O P (periodicCoreSourceProfile O scale z)‖ ≤
      Real.sqrt ((R / ρ) ^ 4 * (360 * R)) * ‖z‖ / scale := by
  let B := ‖z‖ / (scale * Real.sqrt scale)
  let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
  have hsqrt : 0 < Real.sqrt scale := Real.sqrt_pos.mpr hscale
  have hscale3 : 0 < scale ^ 3 := pow_pos hscale _
  have hBsq : B ^ 2 = ‖z‖ ^ 2 / scale ^ 3 := by
    dsimp only [B]
    rw [div_pow, mul_pow, Real.sq_sqrt hscale.le]
    congr 1
  have hprofile := periodicCoreSourceProfile_energy_le hscale O z
  have hv : (1 : ℝ) ^ 3 * (∑ k ∈ O, ‖periodicCoreSourceProfile O scale z k‖ ^ 2) ≤ B ^ 2 := by
    simp only [one_pow, one_mul]
    rw [hBsq]
    apply (le_div_iff₀ hscale3).mpr
    simpa only [mul_comm] using hprofile
  have htest := norm_sq_periodicCoreConvectionSourceTest_le zero_lt_one (mul_pos hρ hscale) (mul_pos hR hscale)
    O hO (by simpa only [mul_one] using hlo) (by simpa only [mul_one] using hhi) P hP
    (periodicCoreSourceProfile O scale z) hv
  have hRρ : (R * scale) / (ρ * scale) = R / ρ := by field_simp [hscale.ne']
  rw [hRρ, hBsq] at htest
  have hKsq : K ^ 2 = (R / ρ) ^ 4 * (360 * R) := Real.sq_sqrt (by positivity)
  have hbound : (scale * ‖periodicCoreConvectionSourceTest 1 O P (periodicCoreSourceProfile O scale z)‖) ^ 2 ≤
      (K * ‖z‖) ^ 2 := by
    calc
      _ = scale ^ 2 * ‖periodicCoreConvectionSourceTest 1 O P (periodicCoreSourceProfile O scale z)‖ ^ 2 := by ring
      _ ≤ scale ^ 2 * ((R / ρ) ^ 4 * (360 * (R * scale) * (‖z‖ ^ 2 / scale ^ 3))) :=
        mul_le_mul_of_nonneg_left htest (sq_nonneg _)
      _ = (K * ‖z‖) ^ 2 := by
        rw [mul_pow, hKsq]
        field_simp [hscale.ne']
        <;> ring
  have hn : scale * ‖periodicCoreConvectionSourceTest 1 O P (periodicCoreSourceProfile O scale z)‖ ≤ K * ‖z‖ :=
    le_of_sq_le_sq hbound (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  change ‖periodicCoreConvectionSourceTest 1 O P (periodicCoreSourceProfile O scale z)‖ ≤ K * ‖z‖ / scale
  exact (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using hn)

end NavierStokes

