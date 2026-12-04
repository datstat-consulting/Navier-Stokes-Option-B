import PeriodicCorePhysicalSource
import PeriodicAffineIntegratedSourceBound

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The physical-time two-input test obtained from the normalized core
    adjoint, including the exact parabolic clock factor. -/
noncomputable def periodicCorePhysicalSourceTest
    (O : Finset WaveVector) (scale origin : ℝ)
    (p₀ p₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) : PhysicalPeriodicSource :=
  let τ := normalizedTime scale origin t
  ((scale : ℂ) ^ 2) • periodicCoreConvectionSourceTest 1 O
    (periodicCoreComplexFilter O (p₀ τ) (p₂ τ) (Q τ) (C τ))
    (periodicCoreSourceProfile O scale (z τ))

/-- The physical interval pairing equals the normalized quadratic pairing
    on the backward detector interval. -/
theorem SolvesOn.integral_periodicCorePhysicalSourceTest_eq_quadratic
    {T ν scale origin start finish : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale)
    (hstart : 0 ≤ start) (hinterval : start ≤ finish) (hfinish : finish < T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (p₀ p₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (z : ℝ → PeriodicCoreEnergySpace O) :
    let P (τ : ℝ) := periodicCoreModeFilter O
      (periodicCoreSignalFilter O (p₀ τ) (p₂ τ) ((Q τ).restrictScalars ℝ) ((C τ).restrictScalars ℝ))
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    (∫ t in Ioc start finish,
      (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) =
    ∫ τ in Ioc (normalizedTime scale origin start) (normalizedTime scale origin finish),
      ⟪periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale (P τ) (c τ)), z τ⟫_ℝ := by
  intro P c
  let W (τ : ℝ) := ⟪periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale (P τ) (c τ)), z τ⟫_ℝ
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc start finish),
      (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with t ht
    have htreg : t ∈ Ico 0 T := ⟨hstart.trans ht.1.le, ht.2.trans_lt hfinish⟩
    have hclock : physicalTime scale origin (normalizedTime scale origin t) = t :=
      physicalTime_normalizedTime hscale.ne' origin t
    have hreg : physicalTime scale origin (normalizedTime scale origin t) ∈ Ico 0 T := by rw [hclock]; exact htreg
    have hpair := hu.real_inner_periodicCoreQuadraticModes_eq_physicalSource hscale hreg O hO
      (p₀ (normalizedTime scale origin t)) (p₂ (normalizedTime scale origin t))
      (Q (normalizedTime scale origin t)) (C (normalizedTime scale origin t))
      (z (normalizedTime scale origin t))
    rw [hclock] at hpair
    change (⟪((scale : ℂ) ^ 2) • _, _⟫_ℂ).re = scale ^ 2 * W (normalizedTime scale origin t)
    rw [inner_smul_left, map_pow, Complex.conj_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa only [W, P, c, hclock] using congrArg (scale ^ 2 * ·) hpair.symm
  exact (integral_congr_ae hpoint).trans (integral_normalizedTime_pullback_real hscale hinterval W)

/-- The physical clock test carries one factor of the root scale; the
    normalized adjoint supplies the remaining time decay. -/
theorem norm_periodicCorePhysicalSourceTest_le
    {scale origin ρ R : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 < R)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (p₀ p₂ : ℝ → WaveVector → ℝ) (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ)
    (hP : ‖periodicCoreComplexFilter O (p₀ (normalizedTime scale origin t)) (p₂ (normalizedTime scale origin t))
      (Q (normalizedTime scale origin t)) (C (normalizedTime scale origin t))‖ ≤ 1) :
    ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤
      scale * Real.sqrt ((R / ρ) ^ 4 * (360 * R)) * ‖z (normalizedTime scale origin t)‖ := by
  unfold periodicCorePhysicalSourceTest
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
  have h := norm_periodicCorePhysicalSourceTest_adjoint_le hscale hρ hR O hO hlo hhi _ hP
    (z (normalizedTime scale origin t))
  calc
    _ ≤ scale ^ 2 * (Real.sqrt ((R / ρ) ^ 4 * (360 * R)) * ‖z (normalizedTime scale origin t)‖ / scale) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp [hscale.ne'] <;> ring

end NavierStokes
