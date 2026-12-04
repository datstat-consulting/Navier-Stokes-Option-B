import PeriodicCoreFilterDefectSource
import PeriodicCoreSourceContinuity

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The adjoint detector for the quadratic filter-defect residual. -/
noncomputable def periodicCoreFilterDefectDetector (O : Finset WaveVector)
    (P : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) :
    PeriodicCoreEnergySpace O := z t - (periodicCoreEnergyMap O (P t)).adjoint (z t)

theorem continuousOn_periodicCoreFilterDefectDetector {I : Set ℝ} (O : Finset WaveVector)
    {P : ℝ → ModeState O →L[ℝ] ModeState O} {z : ℝ → PeriodicCoreEnergySpace O}
    (hP : ContinuousOn P I) (hz : ContinuousOn z I) :
    ContinuousOn (periodicCoreFilterDefectDetector O P z) I := by
  have hmap : ContinuousOn (fun t => periodicCoreEnergyMap O (P t)) I := by
    simpa only [periodicCoreEnergyMap] using
      (continuousOn_const.clm_comp (hP.clm_comp continuousOn_const))
  have hadj : ContinuousOn (fun t => (periodicCoreEnergyMap O (P t)).adjoint) I :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hmap
  exact hz.sub (hadj.clm_apply hz)

theorem norm_periodicCoreFilterDefectDetector_le
    (O : Finset WaveVector) (P : ℝ → ModeState O →L[ℝ] ModeState O)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) (hP : ‖periodicCoreEnergyMap O (P t)‖ ≤ 1) :
    ‖periodicCoreFilterDefectDetector O P z t‖ ≤ 2 * ‖z t‖ := by
  have h : ‖(periodicCoreEnergyMap O (P t)).adjoint (z t)‖ ≤ ‖z t‖ := by
    calc
      _ ≤ ‖(periodicCoreEnergyMap O (P t)).adjoint‖ * ‖z t‖ :=
        ((periodicCoreEnergyMap O (P t)).adjoint).le_opNorm (z t)
      _ = ‖periodicCoreEnergyMap O (P t)‖ * ‖z t‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hP
  exact (norm_sub_le _ _).trans (by linarith)

/-- The filter-defect residual has the same physical source pairing as
    the core test with its defect detector, up to the displayed sign. -/
theorem SolvesOn.integral_periodicCoreFilterDefect_eq_physicalSource
    {T ν scale origin start finish : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale)
    (hstart : 0 ≤ start) (hinterval : start ≤ finish) (hfinish : finish < T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (p₀ p₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (Q' : ℝ → ModeState O →L[ℝ] ModeState O)
    (z : ℝ → PeriodicCoreEnergySpace O) :
    let P (τ : ℝ) := periodicCoreModeFilter O
      (periodicCoreSignalFilter O (p₀ τ) (p₂ τ) ((Q τ).restrictScalars ℝ) ((C τ).restrictScalars ℝ))
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let zd := periodicCoreFilterDefectDetector O P z
    (∫ t in Ioc start finish,
      (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C zd t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    -(∫ τ in Ioc (normalizedTime scale origin start) (normalizedTime scale origin finish),
      ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P τ) (Q' τ) (c τ) 2), z τ⟫_ℝ) := by
  intro P c zd
  rw [hu.integral_periodicCorePhysicalSourceTest_eq_quadratic hscale hstart hinterval hfinish O hO p₀ p₂ Q C zd]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with τ
  have h := real_inner_periodicCoreFilterDefect_eq_quadratic ν scale O (P τ) (Q' τ) (c τ) (z τ)
  change ⟪periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale (P τ) (c τ)), zd τ⟫_ℝ = _
  dsimp only [zd, periodicCoreFilterDefectDetector]
  linarith

/-- On a contractive core, the physical defect source has twice the
    normalized adjoint bound. -/
theorem norm_periodicCoreFilterDefectPhysicalSourceTest_le
    {scale origin ρ R : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 < R)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (p₀ p₂ : ℝ → WaveVector → ℝ) (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ)
    (hP : ‖periodicCoreComplexFilter O (p₀ (normalizedTime scale origin t)) (p₂ (normalizedTime scale origin t))
      (Q (normalizedTime scale origin t)) (C (normalizedTime scale origin t))‖ ≤ 1) :
    let P (τ : ℝ) := periodicCoreModeFilter O
      (periodicCoreSignalFilter O (p₀ τ) (p₂ τ) ((Q τ).restrictScalars ℝ) ((C τ).restrictScalars ℝ))
    let zd := periodicCoreFilterDefectDetector O P z
    ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C zd t‖ ≤
      scale * (2 * Real.sqrt ((R / ρ) ^ 4 * (360 * R))) * ‖z (normalizedTime scale origin t)‖ := by
  intro P zd
  let τ := normalizedTime scale origin t
  have hmap : ‖periodicCoreEnergyMap O (P τ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    have h := (periodicCoreComplexFilter O (p₀ τ) (p₂ τ) (Q τ) (C τ)).le_opNorm x
    rw [periodicCoreComplexFilter_apply] at h
    change ‖periodicCoreEnergyMap O (P τ) x‖ ≤ _ at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have hzd := norm_periodicCoreFilterDefectDetector_le O P z τ hmap
  have hbase := norm_periodicCorePhysicalSourceTest_le hscale hρ hR O hO hlo hhi p₀ p₂ Q C zd t hP
  calc
    _ ≤ scale * Real.sqrt ((R / ρ) ^ 4 * (360 * R)) * ‖zd τ‖ := hbase
    _ ≤ scale * Real.sqrt ((R / ρ) ^ 4 * (360 * R)) * (2 * ‖z τ‖) :=
      mul_le_mul_of_nonneg_left hzd (by positivity)
    _ = _ := by ring

end NavierStokes
