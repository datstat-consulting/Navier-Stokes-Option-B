import PeriodicAffineSelectedPressureBound
import DissipationScaling

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- The exact selected pressure correction on a normalized owned interval
    pays with dissipation on its matched physical interval. -/
theorem SolvesOn.abs_integral_affineSelectedPressure_le_dissipation
    {T ν r s origin scale M A : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale) (hM : 0 < M)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (Ψ : ℝ → Space → Space)
    (E N K : Finset WaveVector)
    (hN : ∀ n ∈ N, M ≤ frequencyMagnitude n) (hK : ∀ n ∈ K, M ≤ frequencyMagnitude n) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    (∀ τ ∈ J, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, tsupport χ ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ J, Continuous (Ψ τ)) →
    (∀ τ ∈ J, Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ τ y)| ^ 2) ≤ A) →
    let clock := physicalTime scale origin
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (m : WaveVector) := if m ∈ K then c τ m else 0
    let P (τ : ℝ) := (↑(scale⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff N (a τ) (b τ) q *
        affineScalarFourierTest (scale⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (fderiv ℝ χ y (Ψ τ y) : ℂ)) q)
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    IntegrableOn (fun τ => (P τ).re) I →
    ν * |∫ τ in I, (P τ).re| ≤
      (9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt E.card * M⁻¹ ^ 2 * A) * scale ^ 2 *
        (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  classical
  intro J hdet hsupport hΨ hAmp clock c a b P I hP
  let C := 9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt E.card * M⁻¹ ^ 2 * A
  let D := dissipationDensity T ν cell u
  let B (τ : ℝ) := dissipationDensity T 1 cell u (clock τ)
  let l := normalizedTime scale origin r
  let q := normalizedTime scale origin s
  have hlq : l ≤ q := normalizedTime_monotone scale origin hrs
  have hBIntPhys : IntervalIntegrable (dissipationDensity T 1 cell u) volume r s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hs cell).mono_set
        (fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hBInt : IntegrableOn B I := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlq).mp (by
    have h := (hBIntPhys.comp_add_right origin).comp_mul_left (c := scale⁻¹ ^ 2)
    simpa only [B, clock, l, q, physicalTime, normalizedTime, inv_pow, div_inv_eq_mul,
      mul_comm (scale ^ 2)] using h)
  have hBIntegral : ν * (∫ τ in I, B τ) = scale ^ 2 *
      (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
    change ν * (∫ τ in Ioc l q, B τ) = _
    rw [← intervalIntegral.integral_of_le hlq, dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs]
    change ν * (∫ τ in l..q, dissipationDensity T 1 cell u (physicalTime scale origin τ)) =
      scale ^ 2 * ∫ x in r..s, D x
    rw [intervalIntegral_comp_physicalTime hscale.ne' origin r s]
    have hD : D = fun x => ν * dissipationDensity T 1 cell u x := by
      funext x
      simp [D, dissipationDensity]
    rw [hD, intervalIntegral.integral_const_mul]
    ring
  have hpoint (τ : ℝ) (hτ : τ ∈ J) : |(P τ).re| ≤ C * B τ := by
    have ht : clock τ ∈ Ico 0 T := physicalTime_mem_Ico hscale.ne' hr hs hτ
    have hbound := hu.norm_affineSelectedPressurePairing_cutoffDerivative_le_cellGradient ht hscale hM
      (e τ) (hdet τ hτ) (center τ) (corner τ) cell hχ (hsupport τ hτ) (hΨ τ hτ) E N K hN hK
    have hD : B τ = cellIntegral cell (gradientSquared (fun x => u (x, clock τ))) := by
      unfold B
      rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht, one_mul]
    calc
      _ ≤ ‖P τ‖ := Complex.abs_re_le_norm _
      _ ≤ _ := by
        rw [hD]
        refine hbound.trans ?_
        dsimp only [C]
        gcongr
        · exact integral_nonneg (gradientSquared_nonneg _)
        · exact hAmp τ hτ
  have hAbs : |∫ τ in I, (P τ).re| ≤ ∫ τ in I, C * B τ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hP.abs (hBInt.const_mul C) ?_)
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact hpoint τ ⟨hτ.1.le, hτ.2⟩
  calc
    _ ≤ ν * ∫ τ in I, C * B τ := mul_le_mul_of_nonneg_left hAbs hν.le
    _ = C * (ν * ∫ τ in I, B τ) := by rw [integral_const_mul]; ring
    _ = _ := by rw [hBIntegral]; dsimp only [C]; ring

end NavierStokes
