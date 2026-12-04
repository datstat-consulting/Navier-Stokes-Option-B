import PeriodicRecordedAffineAnnularPowerPressureBound
import DissipationScaling

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
/-- The pressure correction of the actual power-cutoff source is paid on
    the same prefix. The chart derivative cap multiplies the normalized
    dissipation. -/
theorem SolvesOn.abs_integral_annularPowerPressure_le_dissipation
    {T ν q t origin scale lo B M R A : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 1 ≤ scale) (hqt : q ≤ t) (hLo : 0 < lo) (hB : 1 ≤ B)
    (O : Finset WaveVector) (hO₀ : (0 : WaveVector) ∉ O)
    (hO : ∀ n ∈ O, lo * scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ B * scale)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (Ψ : ℝ → Space → Space) :
    let clock := physicalTime scale origin
    let J := Icc q t
    MapsTo clock J (Ico 0 T) →
    (∀ τ ∈ J, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, tsupport χ ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ J, ContDiff ℝ 1 (Ψ τ)) →
    (∀ τ ∈ J, ∀ y, spatialDivergence (Ψ τ) y = 0) →
    (∀ τ ∈ J, Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ τ y)| ^ 2) ≤ A) →
    let P (τ : ℝ) := affineAnnularPowerPressure scale M R O (e τ) (center τ)
      (fun y => χ y • Ψ τ y) (velocityFourierCoeff (fun x => u (x, clock τ)))
    IntegrableOn (fun τ => (P τ).re) (Ioc q t) →
    ν * |∫ τ in Ioc q t, (P τ).re| ≤ (9 * Real.sqrt ((5 * B) ^ 3) / lo ^ 2) * A *
      (scale * (dissipationMeasure T ν cell u (Ioc (clock q) (clock t))).toReal) := by
  intro clock J hTime hdet hCell hΨ hDiv hAmp P hP
  let W := 9 * Real.sqrt ((5 * B) ^ 3) / lo ^ 2
  let C := W * A / scale
  let r := clock q
  let s := clock t
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hr : 0 ≤ r := (hTime ⟨le_rfl, hqt⟩).1
  have hrs : r ≤ s := physicalTime_monotone scale origin hqt
  have hs : s < T := (hTime ⟨hqt, le_rfl⟩).2
  have hNorm (τ : ℝ) : normalizedTime scale origin (clock τ) = τ := by
    dsimp only [clock, physicalTime, normalizedTime]
    field_simp [hscale₀.ne']; ring
  let Q (τ : ℝ) := dissipationDensity T 1 cell u (clock τ)
  have hQIntPhys : IntervalIntegrable (dissipationDensity T 1 cell u) volume r s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hs cell).mono_set
        (fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hQInt : IntegrableOn Q (Ioc q t) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hqt).mp (by
    have h := (hQIntPhys.comp_add_right origin).comp_mul_left (c := scale⁻¹ ^ 2)
    have hq' : (r - origin) / scale⁻¹ ^ 2 = q := by
      simpa only [r, normalizedTime, inv_pow, div_inv_eq_mul, mul_comm (scale ^ 2)] using hNorm q
    have ht' : (s - origin) / scale⁻¹ ^ 2 = t := by
      simpa only [s, normalizedTime, inv_pow, div_inv_eq_mul, mul_comm (scale ^ 2)] using hNorm t
    rwa [hq', ht'] at h)
  have hQIntegral : ν * (∫ τ in Ioc q t, Q τ) = scale ^ 2 *
      (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
    rw [← intervalIntegral.integral_of_le hqt, dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs]
    change ν * (∫ τ in q..t, dissipationDensity T 1 cell u (physicalTime scale origin τ)) = _
    have hPull : (∫ τ in q..t, dissipationDensity T 1 cell u (physicalTime scale origin τ)) =
        scale ^ 2 * ∫ x in r..s, dissipationDensity T 1 cell u x := by
      have h := intervalIntegral_comp_physicalTime hscale₀.ne' origin r s (dissipationDensity T 1 cell u)
      simpa only [r, s, hNorm] using h
    rw [hPull]
    have hνD : dissipationDensity T ν cell u = fun x => ν * dissipationDensity T 1 cell u x := by
      funext x
      simp [dissipationDensity]
    rw [hνD, intervalIntegral.integral_const_mul]
    ring
  have hpoint (τ : ℝ) (hτ : τ ∈ J) : |(P τ).re| ≤ C * Q τ := by
    have hreg := hTime hτ
    have hEst := norm_affineAnnularPowerPressure_le_cellGradient (M := M) (R := R) hscale hLo hB O hO₀ hO
      (e τ) (hdet τ hτ) (center τ) (corner τ) cell hχ (hCell τ hτ) (hΨ τ hτ) (hDiv τ hτ)
      (hu.smoothPeriodicSolenoidal_slice hreg) ((hu.velocityFourierCoeff_zero_eq_initial hν hreg).trans hmean)
    have hQ : Q τ = cellIntegral cell (gradientSquared (fun x => u (x, clock τ))) := by
      unfold Q
      rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) hreg, one_mul]
    refine (Complex.abs_re_le_norm (P τ)).trans (hEst.trans ?_)
    rw [hQ]
    dsimp only [C, W]
    gcongr
    · exact integral_nonneg (gradientSquared_nonneg _)
    · exact hAmp τ hτ
  have hAbs : |∫ τ in Ioc q t, (P τ).re| ≤ ∫ τ in Ioc q t, C * Q τ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hP.abs (hQInt.const_mul C) ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := q) (b := t))] with τ hτ
    exact hpoint τ (Ioc_subset_Icc_self hτ)
  calc
    _ ≤ ν * ∫ τ in Ioc q t, C * Q τ := mul_le_mul_of_nonneg_left hAbs hν.le
    _ = C * (ν * ∫ τ in Ioc q t, Q τ) := by rw [integral_const_mul]; ring
    _ = _ := by rw [hQIntegral]; dsimp only [C, W, r, s]; field_simp [hscale₀.ne']

#print axioms SolvesOn.abs_integral_annularPowerPressure_le_dissipation

end NavierStokes
