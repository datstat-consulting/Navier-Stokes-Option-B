import PeriodicRecordedAffineWeightedAnnularCoreCommutator
import PeriodicRecordedAffineWeightedAnnularOrderOne
import PeriodicLowCutoffChartContinuity
import PeriodicLowCutoffStoppedDrift
import AffineCoreMovingCommutatorTime

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

theorem WeightedAnnularCutoffChart.coreDrift_eq_periodicTaylor (d : WeightedAnnularCutoffChart)
    (hχ : ContDiff ℝ ∞ d.cutoff) (hc : HasCompactSupport d.cutoff) :
    d.coreDrift hχ hc = periodicLowCutoffTaylorCoefficients d.cutoff hχ hc d.scale d.lowRadius
      (d.frame d.time) (d.center d.time) (d.periodicSlice d.time) := by
  funext i
  apply SchwartzMap.ext
  intro y
  rw [periodicLowCutoffTaylorCoefficients_apply]
  rfl

set_option maxHeartbeats 1900000 in
/-- Bounds on the periodic energy and the frame give drift caps for every
    weighted annular chart of the solution. -/
theorem SolvesOn.exists_periodicSampledAnnular_coreDrift_bounds
    {T ν L I : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hI : 0 ≤ I) :
    ∃ C ≥ (0 : ℝ), ∀ {M origin t : ℝ} (_ : 1 ≤ M) (scale : ℝˣ) (_ : 0 < (scale : ℝ))
      (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
      (_ : physicalTime scale origin t ∈ Ico 0 T)
      (_ : ‖(F t).toContinuousLinearMap‖ ≤ L) (_ : ‖(F t).symm.toContinuousLinearMap‖ ≤ I)
      (O : Finset WaveVector) (m : V → ℝ)
      (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
      {R K : ℝ} (_ : 0 ≤ R) (_ : 0 ≤ K) (_ : ∀ y, |χ y| ≤ 1)
      (_ : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K)
      (_ : tsupport χ ⊆ Metric.closedBall 0 R),
      let d := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
      let D := C * (((scale : ℝ)⁻¹) ^ 3 * M ^ (7 / 2 : ℝ)) * R ^ 2
      (∀ i x, |d.coreDrift hχ hc i x| ≤ D) ∧
        (∀ x, |schwartzDriftDivergence (d.coreDrift hχ hc) x| ≤ 3 * (D * K)) := by
  obtain ⟨C, hC, hessian⟩ := hu.exists_euclideanParabolicLowVelocity_hessian_bound (L := L) hν hI
  refine ⟨C, hC, ?_⟩
  intro M origin t hM scale hscale F center ht hF hFi O m χ hχ hc R K hR hK hχ₁ hχ' hSupport d D
  have hH : 0 ≤ C * (((scale : ℝ)⁻¹) ^ 3 * M ^ (7 / 2 : ℝ)) :=
    mul_nonneg hC (mul_nonneg (pow_nonneg (inv_nonneg.mpr hscale.le) _)
      (Real.rpow_nonneg (zero_le_one.trans hM) _))
  rw [d.coreDrift_eq_periodicTaylor hχ hc]
  exact hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian ht scale (F t) (center t)
    χ hχ hc hH hR hK hχ₁ hχ' hSupport
    (fun y _ => hessian _ ht scale hscale M hM (F t) hF hFi (center t) y)

set_option maxHeartbeats 1700000 in
theorem SolvesOn.continuousOn_periodicSampledAnnular_coreDrift
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (O : Finset WaveVector) (m : V → ℝ)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
    ContinuousOn (fun t => (d t).coreDrift hχ hc) (Icc a b) := by
  intro d
  have h := hu.periodicLowFrequencyChart_cutoffTaylor_continuousOn hν hM hab scale center F hclock hchart χ hχ hc
  apply h.congr
  intro t _
  exact (d t).coreDrift_eq_periodicTaylor hχ hc

set_option maxHeartbeats 2600000 in
/-- Choose an order-one coordinate on the weighted annular path. Pointwise
    uniqueness of the representation makes this choice continuous. -/
theorem SolvesOn.exists_continuous_periodicSampledAnnular_orderOne
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (O : Finset WaveVector) (m : V → ℝ) (hm : ContDiff ℝ 1 m)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (U : ℝ → Packet) (hUc : ContinuousOn U (Icc a b)) :
    let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
    (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity ((d t).slice (chart y))) →
    ∃ z₁ : ℝ → Packet, ContinuousOn z₁ (Icc a b) ∧
      ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (z₁ t) := by
  intro d hU
  let f (t : ℝ) := (d t).sliceSchwartz hχ hc
  choose z₁ hz using (fun t : ℝ => exists_rootSchwartzTestFourierSobolevCoordinate 1 (f t))
  have hz₁ (t : ℝ) (ht : t ∈ Icc a b) : RepresentsFourierSobolev 1 (U t) (z₁ t) := by
    have heq : U t = (f t).toLp 2 vol := by
      apply Lp.ext
      filter_upwards [hU t ht, (f t).coeFn_toLp 2 vol] with y hUy hfy
      exact hUy.trans (((d t).sliceSchwartz_apply hχ hc y).symm.trans hfy.symm)
    rw [heq]
    exact hz t
  exact ⟨z₁, hu.continuousOn_periodicSampledAnnular_representedOrderOne hν hM hab scale F center
    hclock hchart O m hm χ hχ hc U z₁ hUc hU hz₁, hz₁⟩

/-- The child-frame spatial and covector maps extend continuously by
    clamping the time argument to the regular interval. -/
theorem continuous_periodicSampledAnnular_clampedFrames
    {a b : ℝ} (hab : a ≤ b) (F : ℝ → Space ≃L[ℝ] Space)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (hFi : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b)) :
    let A (t : ℝ) := affineEuclideanFrame (F (projIcc a b hab t))
    let D (t : ℝ) := affineFrameInverseTranspose (F (projIcc a b hab t))
    Continuous (fun t => (A t).toContinuousLinearMap) ∧
    Continuous (fun t => (A t).symm.toContinuousLinearMap) ∧
    Continuous (fun t => (D t).toContinuousLinearMap) ∧
    Continuous (fun t => (D t).symm.toContinuousLinearMap) := by
  intro A D
  let clamp (t : ℝ) : ℝ := projIcc a b hab t
  have hClamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hClampMem (t : ℝ) : clamp t ∈ Icc a b := (projIcc a b hab t).property
  have hFc := hF.comp_continuous hClamp hClampMem
  have hFic := hFi.comp_continuous hClamp hClampMem
  refine ⟨?_, ?_, complexAffineOperator.continuous.comp (spatialTranspose.continuous.comp hFic),
    complexAffineOperator.continuous.comp (spatialTranspose.continuous.comp hFc)⟩
  · change Continuous (fun t => chart.symm.toContinuousLinearMap.comp
      ((F (clamp t)).toContinuousLinearMap.comp chart.toContinuousLinearMap))
    exact continuous_const.clm_comp (hFc.clm_comp continuous_const)
  · change Continuous (fun t => chart.symm.toContinuousLinearMap.comp
      ((F (clamp t)).symm.toContinuousLinearMap.comp chart.toContinuousLinearMap))
    exact continuous_const.clm_comp (hFic.clm_comp continuous_const)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3400 in
/-- The first residual on the actual weighted annular strip has the
    drift and diffusion bounds in any negative order `σ ≥ 1`. All constants
    outside the window and packet data are chosen from the frame caps. -/
theorem exists_periodicSampledAnnular_firstResidual_bound
    {σ : ℝ} (hσ : 1 ≤ σ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L I K : ℝ) (hI : 0 ≤ I) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ > (0 : ℝ),
    ∀ {μ : Measure ℝ} [IsFiniteMeasure μ]
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure},
    ∀ (_ : SolvesOn (before T) ν u₀ u p) (_ : 0 ≤ ν) (_ : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (_ : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (_ : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (hvol : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (O : Finset WaveVector) (m : V → ℝ) (_ : ContDiff ℝ 1 m)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (P : Packet →L[ℝ] Packet) (n : ℕ) (U z₁ : ℝ → Packet) (_ : ContinuousOn U (Icc a b)),
    let J := Icc a b
    let clamp (t : ℝ) : ℝ := projIcc a b hab t
    let A (t : ℝ) := affineEuclideanFrame (F (clamp t))
    let D (t : ℝ) := affineFrameInverseTranspose (F (clamp t))
    let hdet (t : ℝ) : LinearMap.det (A t).toLinearEquiv.toLinearMap = 1 :=
      (det_affineEuclideanFrame_eq _).trans (hvol _ (projIcc a b hab t).property)
    let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
    let ρ (t : ℝ) := (d (clamp t)).coreDrift hχ hc
    (∀ t ∈ J, ∀ᵐ y ∂vol, U t y = complexAffineVelocity ((d t).slice (chart y))) →
    (∀ t ∈ J, RepresentsFourierSobolev 1 (U t) (z₁ t)) →
    (∀ t ∈ J, ‖(affineEuclideanFrame (F t)).toContinuousLinearMap‖ ≤ L) →
    (∀ t ∈ J, ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap‖ ≤ I) →
    (∀ t ∈ J, ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ *
      ‖(affineFrameInverseTranspose (F t)).toContinuousLinearMap‖ ≤ K) →
    ∀ {Mρ Bρ E H : ℝ} (hMρ : 0 ≤ Mρ) (hBρ : 0 ≤ Bρ) (_ : 0 ≤ E) (_ : 0 ≤ H)
      (hρ : ∀ t, ∀ i x, |ρ t i x| ≤ Mρ)
      (hdiv : ∀ t x, |schwartzDriftDivergence (ρ t) x| ≤ Bρ),
    (∀ t ∈ J, ‖U t‖ ≤ E) → (∀ t ∈ J, ‖z₁ t‖ ≤ H) →
    let R := J.indicator fun t => P
      (transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (D t) n ψ hψ
        (ρ t) hMρ hBρ (hρ t) (hdiv t) (U t) - ν •
        transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t) (D t) n ψ hψ (z₁ t))
    MemLp R (4 / 3) μ ∧ (eLpNorm R (4 / 3) μ).toReal ≤
      ‖P‖ * (C₁ * ((3 * (2 * Real.pi)) * Mρ + Bρ) * E +
        ν * (C₂ / antiWickMaskRadius n * I * K ^ 2) * H) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hEstimate⟩ :=
    exists_memLp_affineCoreMovingCommutator_of_activeWindow hσ ψ hψ L I K hI
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro μ _ T ν M origin a b u₀ u p hu hν hM hab scale F center hclock hchart hvol
    O m hm χ hχ hc P n U z₁ hUc J clamp A D hdet d ρ hU hz hL hInv hK Mρ Bρ E H hMρ hBρ hE hH
    hρ hdiv hUcap hZcap R
  have hZc := hu.continuousOn_periodicSampledAnnular_representedOrderOne
    hν hM hab scale F center hclock hchart O m hm χ hχ hc U z₁ hUc hU hz
  obtain ⟨_, hF, hFi, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  obtain ⟨hA, hAi, hD, hDi⟩ := continuous_periodicSampledAnnular_clampedFrames hab F hF hFi
  change Continuous (fun t => (A t).toContinuousLinearMap) at hA
  change Continuous (fun t => (A t).symm.toContinuousLinearMap) at hAi
  change Continuous (fun t => (D t).toContinuousLinearMap) at hD
  change Continuous (fun t => (D t).symm.toContinuousLinearMap) at hDi
  have hClamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hClampMem (t : ℝ) : clamp t ∈ J := (projIcc a b hab t).property
  have hρc : Continuous ρ :=
    (hu.continuousOn_periodicSampledAnnular_coreDrift hν hM hab scale F center hclock hchart O m χ hχ hc).comp_continuous
      hClamp hClampMem
  have hJ : MeasurableSet J := measurableSet_Icc
  have hUt : ∀ᵐ t ∂μ.restrict J, ‖U t‖ ≤ E := (ae_restrict_mem hJ).mono (fun t ht => hUcap t ht)
  have hZt : ∀ᵐ t ∂μ.restrict J, ‖z₁ t‖ ≤ H := (ae_restrict_mem hJ).mono (fun t ht => hZcap t ht)
  exact hEstimate (μ := μ) hJ P (A := A) hdet hA hAi (fun t => hL _ (hClampMem t)) (fun t => hInv _ (hClampMem t))
    hD hDi (fun t => hK _ (hClampMem t)) n ρ hρc hMρ hBρ hν hE hH hρ hdiv U z₁
    (hUc.aestronglyMeasurable hJ) (hZc.aestronglyMeasurable hJ) hUt hZt

#print axioms SolvesOn.exists_continuous_periodicSampledAnnular_orderOne
#print axioms SolvesOn.exists_periodicSampledAnnular_coreDrift_bounds
#print axioms exists_periodicSampledAnnular_firstResidual_bound

end NavierStokes
