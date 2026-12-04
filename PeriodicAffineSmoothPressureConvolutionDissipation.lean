import PeriodicAffineSelectedPressureConvolution
import PeriodicAffineSmoothInputPressureDissipation
import PeriodicAffineLowOutputDebitTime

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The pressure of the original smooth input gates is bounded by the
    retained-input convolution and the exact cutoff derivative. -/
theorem SolvesOn.norm_affineSmoothInputPressurePairing_le_cellGradient_convolution
    {T ν t scale M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (hscale : 0 < scale) (hM : 1 ≤ M)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner cell : Space) {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hCell : tsupport χ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {Ψ : Space → Space} (hΨ : Continuous Ψ) (E : Finset WaveVector)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) :
    let D := affineRetainedInputModes M (4 * R)
    let c (n : WaveVector) := (w n : ℂ) • velocityFourierCoeff (fun x => u (x, t)) n
    ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff D c c q *
      affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
        (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q)‖ ≤
      (9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt (20 / M) *
        Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2)) *
          cellIntegral cell (gradientSquared (fun x => u (x, t))) := by
  intro D c
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hOff (n : WaveVector) (hn : n ∉ D) : c n = 0 := by
    have hw₀ : w n = 0 := by
      by_contra h
      exact hn ((mem_affineRetainedInputModes hM₀).mpr (hSupport n h))
    simp only [c, hw₀, Complex.ofReal_zero, zero_smul]
  have hD (n : WaveVector) (hn : n ∈ D) : M ≤ frequencyMagnitude n :=
    ((mem_affineRetainedInputModes hM₀).mp hn).1.le
  have hWork := norm_affineSelectedPressurePairing_cutoffDerivative_le_convolution
    hscale hM e hdet center corner hχ hCell hΨ E D D c c hOff hD hD
  let energy := ∑ n ∈ D, (frequencyMagnitude n * ‖c n‖) ^ 2
  let A := Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2)
  let C := 9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt (20 / M) * A
  have hEnergy : energy ≤ cellIntegral cell (gradientSquared (fun x => u (x, t))) := by
    refine le_trans ?_ (sum_sq_weighted_velocityFourierCoeff_le_cellGradient
      (hu.smoothPeriodicSolenoidal_slice ht) cell D)
    refine Finset.sum_le_sum fun n _ =>
      pow_le_pow_left₀ (mul_nonneg (frequencyMagnitude_nonneg n) (norm_nonneg _)) ?_ 2
    apply mul_le_mul_of_nonneg_left _ (frequencyMagnitude_nonneg n)
    simp only [c, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw n).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw n).2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  change _ ≤ (scale⁻¹ * Real.sqrt scale) * (9 * Real.sqrt (20 / M)) *
    (Real.sqrt energy * Real.sqrt energy) * A at hWork
  change _ ≤ C * _
  calc
    _ ≤ (scale⁻¹ * Real.sqrt scale) * (9 * Real.sqrt (20 / M)) * energy * A := by
      rw [← Real.mul_self_sqrt (show 0 ≤ energy from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hWork
    _ = C * energy := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hEnergy hC

set_option maxHeartbeats 4000000 in
/-- The exact selected pressure on the owned prefix pays with the
    physical dissipation, with no cardinality of the padded output. -/
theorem SolvesOn.abs_integral_smoothInputPressure_cutoffProjectedAdjoint_le_dissipation_convolution
    {K : Set V} (hK : IsCompact K) {T ν r s origin scale M R amp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hM : 1 ≤ M) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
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
        (9 * (scale * Real.sqrt scale) * Real.sqrt (20 / M) * amp) *
          (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro J he hc hdet hCell hz hΦ hrep Ψ hAmp D c pressure I
  let l := normalizedTime scale origin r
  let b := normalizedTime scale origin s
  let clock := physicalTime scale origin
  let G (τ : ℝ) := cellIntegral cell (gradientSquared (fun x => u (x, clock τ)))
  let C := 9 * (scale⁻¹ * Real.sqrt scale) * Real.sqrt (20 / M) * amp
  have hlb : l ≤ b := normalizedTime_monotone scale origin hrs
  have hTime : MapsTo clock J (Ico 0 T) := fun _ ht => physicalTime_mem_Ico hscale.ne' hr hs ht
  have hP : ContinuousOn pressure J :=
    hu.continuousOn_smoothInputPressure_cutoffProjectedAdjoint hK (M := M) (R := R)
      hlb e he center hc hTime z hz Φ hΦ hrep hχ hχc E w
  have hPI : IntegrableOn (fun τ => (pressure τ).re) I :=
    ((Complex.continuous_re.comp_continuousOn hP).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hPI, ?_⟩
  obtain ⟨hG, hGdiss⟩ := hu.integrableOn_normalizedCellGradient_eq_dissipation (origin := origin)
    hν.le hscale hr hrs hs cell
  have hPoint (τ : ℝ) (hτ : τ ∈ J) : |(pressure τ).re| ≤ C * G τ := by
    have hΨ : ContDiff ℝ ∞ (Ψ τ) := contDiff_projectedCutoffAdjointSlice hK z hz Φ hΦ hrep hτ
    have hdiv (y : Space) : spatialDivergence (fun x => χ x • Ψ τ x) y = fderiv ℝ χ y (Ψ τ y) :=
      spatialDivergence_cutoff_of_solenoidal (hχ.differentiable one_ne_zero y)
        (hΨ.differentiable (by simp) y) (spatialDivergence_projectedCutoffAdjointSlice_eq_zero hK z hz Φ hΦ hrep hτ y)
    have hBound := hu.norm_affineSmoothInputPressurePairing_le_cellGradient_convolution
      (hTime hτ) hscale hM (e τ) (hdet τ hτ) (center τ) (corner τ) cell hχ (hCell τ hτ)
      hΨ.continuous E w hw hSupport
    have hG₀ : 0 ≤ G τ := integral_nonneg (gradientSquared_nonneg _)
    calc
      _ ≤ ‖pressure τ‖ := Complex.abs_re_le_norm _
      _ ≤ _ := by
        simp only [pressure, hdiv]
        refine hBound.trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAmp τ hτ) (by positivity)) hG₀
  have hAbs : |∫ τ in I, (pressure τ).re| ≤ ∫ τ in I, C * G τ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hPI.abs (hG.const_mul C) ?_)
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact hPoint τ ⟨hτ.1.le, hτ.2⟩
  calc
    _ ≤ ν * ∫ τ in I, C * G τ := mul_le_mul_of_nonneg_left hAbs hν.le
    _ = C * (ν * ∫ τ in I, G τ) := by rw [integral_const_mul]; ring
    _ = _ := by
      rw [hGdiss]
      dsimp only [C]
      field_simp [hscale.ne'] <;> ring

end NavierStokes
