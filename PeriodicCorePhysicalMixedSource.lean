import PeriodicCoreMixedSource
import PeriodicCoreSupportedRegistry
import PeriodicCorePhysicalSource

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- A physical source test with independently selected core input filters. -/
noncomputable def periodicCorePhysicalMixedSourceTest
    (O : Finset WaveVector) (scale origin : ℝ)
    (P Q : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) : PhysicalPeriodicSource :=
  let τ := normalizedTime scale origin t
  ((scale : ℂ) ^ 2) • periodicCoreMixedSourceTest 1 O (P τ) (Q τ)
    (periodicCoreSourceProfile O scale (z τ))

theorem periodicCorePhysicalMixedSourceTest_repr_eq_zero_of_notMem
    (O : Finset WaveVector) (scale origin : ℝ)
    (P Q : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) (i : PeriodicSourceIndex)
    (hi : i ∉ periodicCoreSourcePairs O) :
    physicalPeriodicSourceBasis.repr (periodicCorePhysicalMixedSourceTest O scale origin P Q z t) i = 0 := by
  obtain ⟨H, hH⟩ := periodicCoreMixedSourceTest_exists_finite 1 O
    (P (normalizedTime scale origin t)) (Q (normalizedTime scale origin t))
    (periodicCoreSourceProfile O scale (z (normalizedTime scale origin t)))
  have hzero : physicalPeriodicSourceBasis.repr
      (finitePeriodicSourceTest 1 (periodicCoreSourcePairs O) H) i = 0 :=
    finitePeriodicSourceTest_one_repr_eq_zero_of_notMem _ H i hi
  change physicalPeriodicSourceBasis.repr
    (finitePeriodicSourceTest 1 ((O.product (Finset.univ : Finset (Fin 3))).product
      (O.product (Finset.univ : Finset (Fin 3)))) H) i = 0 at hzero
  dsimp only [periodicCorePhysicalMixedSourceTest]
  rw [hH, map_smul, lp.coeFn_smul, Pi.smul_apply, hzero, smul_zero]

/-- At physical Fourier normalization the two-input core test has the
    normalized adjoint bound divided by the root scale. -/
theorem norm_periodicCorePhysicalMixedSourceTest_adjoint_le
    {scale ρ R : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 < R)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (z : PeriodicCoreEnergySpace O) :
    ‖periodicCoreMixedSourceTest 1 O P Q (periodicCoreSourceProfile O scale z)‖ ≤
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
  have htest := norm_sq_periodicCoreMixedSourceTest_le zero_lt_one (mul_pos hρ hscale) (mul_pos hR hscale)
    O hO (by simpa only [mul_one] using hlo) (by simpa only [mul_one] using hhi) P Q hP hQ
    (periodicCoreSourceProfile O scale z) hv
  have hRρ : (R * scale) / (ρ * scale) = R / ρ := by field_simp [hscale.ne']
  rw [hRρ, hBsq] at htest
  have hKsq : K ^ 2 = (R / ρ) ^ 4 * (360 * R) := Real.sq_sqrt (by positivity)
  have hbound : (scale * ‖periodicCoreMixedSourceTest 1 O P Q (periodicCoreSourceProfile O scale z)‖) ^ 2 ≤
      (K * ‖z‖) ^ 2 := by
    calc
      _ = scale ^ 2 * ‖periodicCoreMixedSourceTest 1 O P Q (periodicCoreSourceProfile O scale z)‖ ^ 2 := by ring
      _ ≤ scale ^ 2 * ((R / ρ) ^ 4 * (360 * (R * scale) * (‖z‖ ^ 2 / scale ^ 3))) :=
        mul_le_mul_of_nonneg_left htest (sq_nonneg _)
      _ = (K * ‖z‖) ^ 2 := by
        rw [mul_pow, hKsq]
        field_simp [hscale.ne']
        <;> ring
  have hn : scale * ‖periodicCoreMixedSourceTest 1 O P Q (periodicCoreSourceProfile O scale z)‖ ≤ K * ‖z‖ :=
    le_of_sq_le_sq hbound (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  change ‖periodicCoreMixedSourceTest 1 O P Q (periodicCoreSourceProfile O scale z)‖ ≤ K * ‖z‖ / scale
  exact (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using hn)

/-- The physical clock contributes one factor of the root scale. -/
theorem norm_periodicCorePhysicalMixedSourceTest_le
    {scale origin ρ R : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 < R)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P Q : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ)
    (hP : ‖P (normalizedTime scale origin t)‖ ≤ 1) (hQ : ‖Q (normalizedTime scale origin t)‖ ≤ 1) :
    ‖periodicCorePhysicalMixedSourceTest O scale origin P Q z t‖ ≤
      scale * Real.sqrt ((R / ρ) ^ 4 * (360 * R)) * ‖z (normalizedTime scale origin t)‖ := by
  unfold periodicCorePhysicalMixedSourceTest
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
  have h := norm_periodicCorePhysicalMixedSourceTest_adjoint_le hscale hρ hR O hO hlo hhi _ _ hP hQ
    (z (normalizedTime scale origin t))
  calc
    _ ≤ scale ^ 2 * (Real.sqrt ((R / ρ) ^ 4 * (360 * R)) * ‖z (normalizedTime scale origin t)‖ / scale) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp [hscale.ne'] <;> ring

end NavierStokes
