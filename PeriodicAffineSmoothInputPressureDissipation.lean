import PeriodicAffineSmoothInputPressureContinuity
import DissipationScaling

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5400000 in
/-- The pressure selected by the smooth input gate and the actual
    cutoff adjoint is integrated on the matching physical prefix. -/
theorem SolvesOn.abs_integral_smoothInputPressure_cutoffProjectedAdjoint_le_dissipation
    {K : Set V} (hK : IsCompact K) {T ν r s origin scale M R amp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hM : 0 < M) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (z : ℝ → Packet) (Φ : V × ℝ → C³)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (E : Finset WaveVector) (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) J → ContinuousOn center J →
    (∀ τ ∈ J, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, tsupport χ ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ J, z τ ∈ packetFourierBand K) →
    ContinuousOn Φ (univ ×ˢ J) →
    (∀ τ ∈ J, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³)) →
    let Ψ (τ : ℝ) (y : Space) := complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ J, Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ τ y)| ^ 2) ≤ amp) →
    let D := affineRetainedInputModes M (4 * R)
    let c (τ : ℝ) (q : WaveVector) :=
      (w q : ℂ) • velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) q
    let pressure (τ : ℝ) := (↑(scale⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff D (c τ) (c τ) q *
        affineScalarFourierTest (scale⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (fun y => χ y • Ψ τ y) y : ℂ)) q)
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    IntegrableOn (fun τ => (pressure τ).re) I ∧
      ν * |∫ τ in I, (pressure τ).re| ≤
        (9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt E.card * M⁻¹ ^ 2 * amp) * scale ^ 2 *
          (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro J he hc hdet hCell hz hΦ hrep Ψ hAmp D c pressure I
  let l := normalizedTime scale origin r
  let b := normalizedTime scale origin s
  let clock := physicalTime scale origin
  let F (τ : ℝ) := dissipationDensity T 1 cell u (clock τ)
  let C := 9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt E.card * M⁻¹ ^ 2 * amp
  have hlb : l ≤ b := normalizedTime_monotone scale origin hrs
  have hTime : MapsTo clock J (Ico 0 T) :=
    fun _ ht => physicalTime_mem_Ico hscale.ne' hr hs ht
  have hP : ContinuousOn pressure J :=
    hu.continuousOn_smoothInputPressure_cutoffProjectedAdjoint hK (M := M) (R := R)
      hlb e he center hc hTime z hz Φ hΦ hrep hχ hχc E w
  have hPI : IntegrableOn (fun τ => (pressure τ).re) I :=
    ((Complex.continuous_re.comp_continuousOn hP).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hPI, ?_⟩
  have hFPhys : IntervalIntegrable (dissipationDensity T 1 cell u) volume r s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hs cell).mono_set
        (fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hFInt : IntegrableOn F I := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlb).mp (by
    have h := (hFPhys.comp_add_right origin).comp_mul_left (c := scale⁻¹ ^ 2)
    simpa only [F, clock, l, b, physicalTime, normalizedTime, inv_pow, div_inv_eq_mul,
      mul_comm (scale ^ 2)] using h)
  have hFIntegral : ν * (∫ τ in I, F τ) = scale ^ 2 *
      (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
    change ν * (∫ τ in Ioc l b, F τ) = _
    rw [← intervalIntegral.integral_of_le hlb, dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs]
    change ν * (∫ τ in l..b, dissipationDensity T 1 cell u (physicalTime scale origin τ)) =
      scale ^ 2 * ∫ x in r..s, dissipationDensity T ν cell u x
    rw [intervalIntegral_comp_physicalTime hscale.ne' origin r s]
    have hD : dissipationDensity T ν cell u = fun x => ν * dissipationDensity T 1 cell u x := by
      funext x
      simp [dissipationDensity]
    rw [hD, intervalIntegral.integral_const_mul]
    ring
  have hpoint (τ : ℝ) (hτ : τ ∈ J) : |(pressure τ).re| ≤ C * F τ := by
    have ht : clock τ ∈ Ico 0 T := hTime hτ
    have hΨ : ContDiff ℝ ∞ (Ψ τ) := contDiff_projectedCutoffAdjointSlice hK z hz Φ hΦ hrep hτ
    have hBound := hu.norm_affineSmoothInputPressurePairing_le_cellGradient ht hscale hM
      (e τ) (hdet τ hτ) (center τ) (corner τ) cell hχ (hCell τ hτ) hΨ.continuous E w hw hSupport
    have hdiv (y : Space) : spatialDivergence (fun x => χ x • Ψ τ x) y =
        fderiv ℝ χ y (Ψ τ y) :=
      spatialDivergence_cutoff_of_solenoidal (hχ.differentiable one_ne_zero y)
        (hΨ.differentiable (by simp) y) (spatialDivergence_projectedCutoffAdjointSlice_eq_zero hK z hz Φ hΦ hrep hτ y)
    have hF : F τ = cellIntegral cell (gradientSquared (fun x => u (x, clock τ))) := by
      unfold F
      rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht, one_mul]
    calc
      _ ≤ ‖pressure τ‖ := Complex.abs_re_le_norm _
      _ ≤ _ := by
        simp only [pressure, hdiv]
        rw [hF]
        refine hBound.trans ?_
        dsimp only [C]
        gcongr
        · exact integral_nonneg (gradientSquared_nonneg _)
        · exact hAmp τ hτ
  have hAbs : |∫ τ in I, (pressure τ).re| ≤ ∫ τ in I, C * F τ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hPI.abs (hFInt.const_mul C) ?_)
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact hpoint τ ⟨hτ.1.le, hτ.2⟩
  calc
    _ ≤ ν * ∫ τ in I, C * F τ := mul_le_mul_of_nonneg_left hAbs hν.le
    _ = C * (ν * ∫ τ in I, F τ) := by rw [integral_const_mul]; ring
    _ = _ := by rw [hFIntegral]; dsimp only [C]; ring

#print axioms SolvesOn.abs_integral_smoothInputPressure_cutoffProjectedAdjoint_le_dissipation

end NavierStokes
