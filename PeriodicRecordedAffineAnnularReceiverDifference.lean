import PeriodicAffineAnnularGatedSourceBound
import PeriodicRecordedAffineAnnularHighWorkContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem SolvesOn.norm_physicalSource_at_clock_eq_scaledGradient
    {T ν a origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ha : 0 < a)
    (ht : physicalTime a origin t ∈ Ico 0 T) (cell : Space) :
    ‖normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime a origin t)‖ =
      a * normalizedGradientIntegral a origin cell (fun _ => 0)
        (fun _ => ContinuousLinearEquiv.refl ℝ Space) u t := by
  let q := physicalTime a origin t
  have hUnit : physicalTime 1 0 q = q := by simp [physicalTime]
  have hTime : physicalTime 1 0 q ∈ Ico 0 T := hUnit.symm ▸ ht
  rw [norm_normalizedFourierSourceAt hu zero_lt_one hTime cell (fun _ => 0),
    normalizedGradientIntegral_refl_eq hu.velocitySmooth zero_lt_one hTime,
    normalizedGradientIntegral_refl_eq hu.velocitySmooth ha ht cell (fun _ => 0),
    hUnit, inv_one, one_mul]
  field_simp [ha.ne']
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
/-- The signed difference of two cutoff receivers on the same hard-annular
    high convection is bounded by the derivative energy of their physical
    profile difference and the dissipation of the actual window. -/
theorem SolvesOn.annularHigh_cutoffReceiver_difference_le_dissipation
    {T ν M origin a b lo E ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hab : a ≤ b) (hlo : 0 < lo) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (O : Finset WaveVector) (hO : ∀ n ∈ O, lo * (scale : ℝ) ≤ frequencyMagnitude n)
    (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (hCenter : ContinuousOn center (Icc a b))
    (hFrame : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E)
    (hDet : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (hMean : ∀ t ∈ Icc a b, velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0)
    (χ : Fin 2 → V → ℝ) (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hc : ∀ i, HasCompactSupport (χ i))
    (hCell : ∀ i t, t ∈ Icc a b → tsupport (χ i ∘ chart.symm) ⊆
      affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
        {x : Space | ∀ j, x j ∈ Ioc (corner t j) (corner t j + 1)})
    (Ψ : Fin 2 → V × ℝ → C³) (hΨ : ∀ i, ContinuousOn (Ψ i) (univ ×ˢ Icc a b))
    (hΨs : ∀ i t, t ∈ Icc a b → ContDiff ℝ 1 (fun y : V => Ψ i (y, t))) :
    let x := (scale : ℝ)
    let θ (i : Fin 2) (t : ℝ) (y : Space) := χ i (chart.symm y) • complexPacketRealVelocity (Ψ i (chart.symm y, t))
    let work (i : Fin 2) (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ i (y, t)))
      (periodicTerminalAnnularCutoffHigh M scale origin O F center (χ i ∘ chart.symm) u (chart y, t))
    (∀ t ∈ Icc a b, (∫ y, ‖fderiv ℝ (θ 0 t - θ 1 t) y‖ ^ 2) ≤ ε ^ 2) →
    ν * |∫ t in a..b, work 0 t - work 1 t| ≤
      Real.sqrt (81 * (360 / lo) * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2) * ε *
        (x * (dissipationMeasure T ν cell u (Ioc (physicalTime scale origin a) (physicalTime scale origin b))).toReal) := by
  intro x θ work hεD
  have hx : 0 < x := zero_lt_one.trans_le hscale
  let C := 81 * (360 / lo) * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let clock := physicalTime scale origin
  let J := Icc a b
  let D := normalizedGradientIntegral x origin cell (fun _ => 0)
    (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hW (i : Fin 2) := hu.continuousOn_periodicTerminalAnnularCutoffHigh_work (M := M)
    hab scale O F center hTime hF hCenter (χ i) (hχ i).continuous (hc i) (Ψ i) (hΨ i)
  have hPoint (t : ℝ) (ht : t ∈ J) :
      |work 0 t - work 1 t| ≤ (Real.sqrt C * ε) * D t := by
    let w := θ 0 t - θ 1 t
    have hθ (i : Fin 2) : ContDiff ℝ 1 (θ i t) := (hχ i).comp chart.symm.contDiff |>.smul
      (complexPacketRealVelocity.contDiff.comp ((hΨs i t ht).comp chart.symm.contDiff))
    have hθc (i : Fin 2) : HasCompactSupport (θ i t) := ((hc i).comp_homeomorph chart.symm.toHomeomorph).smul_right
    have hθCell (i : Fin 2) : tsupport (θ i t) ⊆ affinePosition x (center t) (F t) ⁻¹'
        {y : Space | ∀ j, y j ∈ Ioc (corner t j) (corner t j + 1)} := by
      refine (closure_mono ?_).trans (hCell i t ht)
      intro y hy hzero
      have hzero' : χ i (chart.symm y) = 0 := hzero
      apply hy
      change χ i (chart.symm y) • complexPacketRealVelocity (Ψ i (chart.symm y, t)) = 0
      rw [hzero', zero_smul]
    have hw : ContDiff ℝ 1 w := (hθ 0).sub (hθ 1)
    have hwc : HasCompactSupport w := (hθc 0).sub (hθc 1)
    have hwCell : tsupport w ⊆ affinePosition x (center t) (F t) ⁻¹'
        {y : Space | ∀ j, y j ∈ Ioc (corner t j) (corner t j + 1)} :=
      (tsupport_sub _ _).trans (union_subset (hθCell 0) (hθCell 1))
    let normSquare (A : Space →L[ℝ] Space) : ℝ := ‖A‖ ^ 2
    have hwGradSupp : HasCompactSupport (normSquare ∘ fderiv ℝ w) :=
      (hwc.fderiv ℝ).comp_left (by simp [normSquare])
    have hwGrad : Integrable (fun y => ‖fderiv ℝ w y‖ ^ 2) :=
      ((hw.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hwGradSupp
    let S : Set WaveVector := {n | M < frequencyMagnitude n}
    have hKernels (j i : Fin 3) := exists_affineHighDerivativeKernel_source_bound hscale zero_lt_one (F t)
      (hDet t ht) (center t) (corner t) hw hwc hwCell S j i
    choose hk _ using hKernels
    let g : PhysicalPeriodicSource := ∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
      (affineHighDerivativeKernel x (F t) (center t) w S q.1 q.2) (hk q.1 q.2)
    have hg : AffineHighDerivativeSourceBundle x (F t) (center t) w S g := ⟨hk, rfl⟩
    have hNorm := scaled_norm_sq_annularOutputProjection_affineHighDerivativeSource_le hscale hlo hE (F t)
      (hFrame t ht).1 (hFrame t ht).2 (hDet t ht) (center t) (corner t) hw hwCell hwGrad O hO S g hg
    have hBoundSq : (x * ‖physicalAnnularOutputProjection O g‖) ^ 2 ≤ (Real.sqrt C * ε) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC]
      exact hNorm.trans (mul_le_mul_of_nonneg_left (hεD t ht) hC)
    have hBound := (sq_le_sq₀ (mul_nonneg hx.le (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) hε)).mp hBoundSq
    let A : Space →L[ℝ] Space := x⁻¹ • (F t).toContinuousLinearMap
    let c := velocityFourierCoeff (fun y => u (y, clock t))
    let cLow := velocityFourierCoeff (periodicLowFrequencyVelocity M (fun y => u (y, clock t)))
    let N (y : Space) := spatialTranspose A
      (x⁻¹ ^ 2 • periodicTerminalSectionRead O (fullConvection c c - fullConvection cLow c) (A y + center t))
    let H := normalizedFourierSourceAt hu zero_lt_one 0 (clock t)
    have hp := hu.inner_annularOutput_affineHighSource_re_eq_physical (hTime ht) (hMean t ht) hw hwc hg O
    change (⟪physicalAnnularOutputProjection O g, H⟫_ℂ).re = -(∫ y, dotVelocity (w y) (N y)) at hp
    have hForce (i : Fin 2) (y : V) :
        periodicTerminalAnnularCutoffHigh M scale origin O F center (χ i ∘ chart.symm) u (chart y, t) =
          -(χ i y • N (chart y)) := by
      simp only [periodicTerminalAnnularCutoffHigh, Function.comp_apply, chart.symm_apply_apply,
        parabolicFrame_toCLM, parabolicFrame_apply, N, A, c, cLow, clock, ContinuousLinearMap.smul_apply] <;> rfl
    have hChartVol : MeasurePreserving (chart : V → Space) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    let read (i : Fin 2) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ i (y, t)))
      (periodicTerminalAnnularCutoffHigh M scale origin O F center (χ i ∘ chart.symm) u (chart y, t))
    have hReadInt (i : Fin 2) : Integrable (read i) := (hW i).2 t ht
    have hRead : work 0 t - work 1 t = (⟪physicalAnnularOutputProjection O g, H⟫_ℂ).re := by
      change (∫ y : V, read 0 y) - (∫ y : V, read 1 y) = _
      rw [hp, ← integral_neg, ← hChartVol.integral_comp chart.toHomeomorph.measurableEmbedding]
      rw [← integral_sub (hReadInt 0) (hReadInt 1)]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change read 0 y - read 1 y = -dotVelocity (w (chart y)) (N (chart y))
      dsimp only [read]
      rw [hForce 0 y, hForce 1 y]
      simp only [w, θ, Pi.sub_apply, chart.symm_apply_apply, dotVelocity, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hH : ‖H‖ = x * D t := hu.norm_physicalSource_at_clock_eq_scaledGradient hx (hTime ht) cell
    have hPos : 0 ≤ x * D t := by rw [← hH]; exact norm_nonneg _
    have hDnonneg : 0 ≤ D t := nonneg_of_mul_nonneg_right hPos hx
    rw [hRead]
    calc
      _ ≤ ‖⟪physicalAnnularOutputProjection O g, H⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖physicalAnnularOutputProjection O g‖ * ‖H‖ := norm_inner_le_norm _ _
      _ = (x * ‖physicalAnnularOutputProjection O g‖) * D t := by rw [hH]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBound hDnonneg
  let r := clock a
  let s := clock b
  have hr : 0 ≤ r := (hTime ⟨le_rfl, hab⟩).1
  have hs : s < T := (hTime ⟨hab, le_rfl⟩).2
  have hrs : r ≤ s := physicalTime_monotone scale origin hab
  have hna : normalizedTime x origin r = a := by
    dsimp only [r, clock, normalizedTime, physicalTime, x]
    field_simp [scale.ne_zero] <;> ring
  have hnb : normalizedTime x origin s = b := by
    dsimp only [s, clock, normalizedTime, physicalTime, x]
    field_simp [scale.ne_zero] <;> ring
  have hDI : IntegrableOn D (Ioc a b) := by
    simpa only [D, hna, hnb] using normalizedGradientIntegral_integrableOn_refl
      (origin := origin) hu.velocitySmooth hx hr hrs hs cell (fun _ => 0)
  have hD : (∫ t in Ioc a b, D t) = x * ((dissipationMeasure T ν cell u (Ioc r s)).toReal / ν) := by
    simpa only [D, hna, hnb] using normalizedDissipation_integral_eq_refl
      (origin := origin) hu.velocitySmooth hν hx hr hrs hs cell (fun _ => 0)
  have hWi (i : Fin 2) : IntegrableOn (work i) (Ioc a b) :=
    (hW i).1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hDebit : |∫ t in Ioc a b, work 0 t - work 1 t| ≤
      (Real.sqrt C * ε) * (x * ((dissipationMeasure T ν cell u (Ioc r s)).toReal / ν)) := by
    calc
      _ ≤ ∫ t in Ioc a b, |work 0 t - work 1 t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioc a b, (Real.sqrt C * ε) * D t := by
        apply integral_mono_ae ((hWi 0).sub (hWi 1)).abs (hDI.const_mul _)
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with t ht
        exact hPoint t (Ioc_subset_Icc_self ht)
      _ = _ := by rw [integral_const_mul, hD]
  rw [intervalIntegral.integral_of_le hab]
  let μ := (dissipationMeasure T ν cell u (Ioc r s)).toReal
  change ν * |∫ t in Ioc a b, work 0 t - work 1 t| ≤ (Real.sqrt C * ε) * (x * μ)
  have hCancel : ν * ((Real.sqrt C * ε) * (x * (μ / ν))) = (Real.sqrt C * ε) * (x * μ) := by
    field_simp [hν.ne'] <;> ring
  exact (mul_le_mul_of_nonneg_left hDebit hν.le).trans_eq hCancel

#print axioms SolvesOn.annularHigh_cutoffReceiver_difference_le_dissipation

end NavierStokes
