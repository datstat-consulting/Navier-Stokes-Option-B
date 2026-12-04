import PeriodicAffineHeatFloorCellWidthMetricCoefficients
import AffineMetricUniformClassGenerator
import AffineEuclideanFrameBound
import AffineSolenoidalDualContinuum
import AffinePeriodicFrameRegularity
import PeriodicLowCutoffChartContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The backward rate set by viscosity, the annular floor, and the frame bound. -/
noncomputable def periodicAffineCellWidthAdjointRate (ν E rad : ℝ) : ℝ :=
  ν * ((2 * Real.pi) ^ 2 * rad ^ 2) /
    (2 * (1 + ‖chart.symm.toContinuousLinearMap‖ * E * ‖chart.toContinuousLinearMap‖) ^ 2)

theorem periodicAffineCellWidthAdjointRate_pos {ν E rad : ℝ}
    (hν : 0 < ν) (hE : 0 ≤ E) (hrad : 0 < rad) :
    0 < periodicAffineCellWidthAdjointRate ν E rad := by
  unfold periodicAffineCellWidthAdjointRate
  positivity

private theorem exists_cellWidth_metric_gap {ν E rad B₀ : ℝ}
    (hν : 0 < ν) (hE : 0 < E) (hrad : 0 < rad) :
    let κ := ν * ((2 * Real.pi) ^ 2 * rad ^ 2) / (2 * E ^ 2)
    0 < κ ∧ ∃ Λ ≥ (1 : ℝ), ∀ q ≥ Λ,
      (κ + B₀ * q ^ (-(1 / 18 : ℝ)) / 2) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * rad ^ 2) := by
  intro κ
  let C := ν * ((2 * Real.pi) ^ 2 * rad ^ 2)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hBudget : (2 * κ) * E ^ 2 = C := by
    change (2 * (C / (2 * E ^ 2))) * E ^ 2 = C
    field_simp [hE.ne']
  have hLimit : Tendsto (fun q : ℝ => B₀ * q ^ (-(1 / 18 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 18)).const_mul B₀
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_order.mp hLimit).2 (2 * κ) (by positivity))
  refine ⟨hκ, max 1 L, le_max_left _ _, fun q hq => ?_⟩
  have hSmall := hL q ((le_max_right _ _).trans hq)
  change (κ + B₀ * q ^ (-(1 / 18 : ℝ)) / 2) * E ^ 2 ≤ C
  rw [← hBudget]
  exact mul_le_mul_of_nonneg_right (by linarith only [hSmall]) (sq_nonneg _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
private theorem SolvesOn.exists_cellWidth_drift_caps
    {T ν E D W : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hE : 0 ≤ E) (hD : 0 ≤ D) (hW : 0 < W)
    (χ₀ : Space → ℝ) (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₀c : HasCompactSupport χ₀) (hχ₀₁ : ∀ y, |χ₀ y| ≤ 1) :
    ∃ M₀ ≥ (0 : ℝ), ∃ B₀ ≥ (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ scale : ℝˣ, 1 ≤ (scale : ℝ) →
      ∀ M ≥ 1, M ≤ D * (scale : ℝ) ^ (5 / 9 : ℝ) →
      ∀ F : Space ≃L[ℝ] Space, ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ x : Space, let cut : V → ℝ := scaledCutoff ((scale : ℝ) / W) χ₀ ∘ chart
      ∀ (hχ : ContDiff ℝ ∞ cut) (hc : HasCompactSupport cut),
      let ρ := periodicLowCutoffTaylorCoefficients cut hχ hc scale M F x (fun y => u (y, t))
      (∀ i y, |ρ i y| ≤ M₀ * (scale : ℝ) ^ (17 / 18 : ℝ)) ∧
      (∀ y, |schwartzDriftDivergence ρ y| ≤ B₀ * (scale : ℝ) ^ (-(1 / 18 : ℝ))) := by
  let C : Packet →L[ℝ] Packet := 0
  have hData := @SolvesOn.exists_periodicAffine_heatFloor_cellWidth_metric_coefficients
    T ν E D W u₀ u p hu hν hE hD hW χ₀ hχ₀ hχ₀c hχ₀₁ (∅ : Set V) isCompact_empty C
  obtain ⟨_, _, _, _, _, _, M₀, hM₀, B₀, hB₀, hCoeffs⟩ := hData
  refine ⟨M₀, hM₀, B₀, hB₀, ?_⟩
  intro t ht scale hscale M hM hcut F hF hFi x cut hχ hc
  exact (hCoeffs t ht scale hscale M hM hcut F hF hFi x hχ hc).2.2.2

private theorem exists_cellWidth_frameJet_bound {a b : ℝ}
    (j : ℝ → Space →L[ℝ] Space) (hj : ContinuousOn j (Icc a b)) :
    ∃ J ≥ (0 : ℝ), ∀ t ∈ Icc a b, ‖j t‖ ≤ J := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn (f := j) hj
  exact ⟨max 0 C, le_max_left _ _, fun t ht => (hC t ht).trans (le_max_right _ _)⟩

/-- The fixed-cutoff generator and its decaying backward solutions on an annular chart. -/
noncomputable abbrev PeriodicAffineCellWidthBackwardAdjoint
    (T ν E D W : ℝ) (u : Velocity) (χ₀ : Space → ℝ)
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet) (κ Λ : ℝ) : Prop :=
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      ∀ M ≥ 1, M ≤ D * (scale : ℝ) ^ (5 / 9 : ℝ) →
      ∀ a b : ℝ, a ≤ b → ∀ origin : ℝ, ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
      let J := Icc a b
      let clock := physicalTime scale origin
      MapsTo clock J (Ico 0 T) →
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun y => u (y, clock t)))
        ((scale : ℝ)⁻¹ ^ 2) center F J →
      (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
      let cut : V → ℝ := scaledCutoff ((scale : ℝ) / W) χ₀ ∘ chart
      ∀ (hχ : ContDiff ℝ ∞ cut) (hc : HasCompactSupport cut),
      let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients cut hχ hc scale M (F t) (center t)
        (fun y => u (y, clock t))
      let Fprime (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
        (fderiv ℝ (periodicLowFrequencyVelocity M (fun y => u (y, clock t)))
          (center t)).comp (F t).toContinuousLinearMap
      letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let S (t : ℝ) := affineFramePacketStretch (F t) (Fprime t)
      let R (t : ℝ) := affineCompactBandDrift hK C (ρ t)
      let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
      ∃ (B Diff : ℝ → Packet →L[ℝ] Packet) (Mcap Bcap : ℝ),
        0 ≤ Mcap ∧ 0 ≤ Bcap ∧ ContinuousOn B J ∧
        (∀ t ∈ J, ∀ i y, |ρ t i y| ≤ Mcap) ∧ (∀ t ∈ J, ∀ y, |schwartzDriftDivergence (ρ t) y| ≤ Bcap) ∧
        (∀ t ∈ J, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
          (𝓕 (Diff t v) : Packet) ξ =
            ((ν * (-affineMetricDiffusionSymbol (affineEuclideanFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ) ∧
        (∀ t v, (B t).adjoint v = Diff t v + P (L
          (-(G t).adjoint ((S t).adjoint (L (P v))) + (G t).adjoint ((R t).adjoint (L (P v)))))) ∧
        ∀ φ ∈ annularEuclideanSolenoidalBand K, ∃ z : ℝ → Packet, z b = φ ∧
          (∀ t ∈ J, HasDerivWithinAt z ((B t).adjoint (z t)) J t) ∧
          (∀ t ∈ J, z t ∈ annularEuclideanSolenoidalBand K) ∧
          (∀ t ∈ J, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
            Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖)

/-- The same generator with its coercive gap on the actual solenoidal band. -/
noncomputable abbrev PeriodicAffineCellWidthBackwardAdjointWithGap
    (T ν E D W : ℝ) (u : Velocity) (χ₀ : Space → ℝ)
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet) (κ Λ : ℝ) : Prop :=
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      ∀ M ≥ 1, M ≤ D * (scale : ℝ) ^ (5 / 9 : ℝ) →
      ∀ a b : ℝ, a ≤ b → ∀ origin : ℝ, ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
      let J := Icc a b
      let clock := physicalTime scale origin
      MapsTo clock J (Ico 0 T) →
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun y => u (y, clock t)))
        ((scale : ℝ)⁻¹ ^ 2) center F J →
      (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
      let cut : V → ℝ := scaledCutoff ((scale : ℝ) / W) χ₀ ∘ chart
      ∀ (hχ : ContDiff ℝ ∞ cut) (hc : HasCompactSupport cut),
      let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients cut hχ hc scale M (F t) (center t)
        (fun y => u (y, clock t))
      let Fprime (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
        (fderiv ℝ (periodicLowFrequencyVelocity M (fun y => u (y, clock t)))
          (center t)).comp (F t).toContinuousLinearMap
      letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let S (t : ℝ) := affineFramePacketStretch (F t) (Fprime t)
      let R (t : ℝ) := affineCompactBandDrift hK C (ρ t)
      let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
      ∃ (B Diff : ℝ → Packet →L[ℝ] Packet) (Mcap Bcap : ℝ),
        0 ≤ Mcap ∧ 0 ≤ Bcap ∧ ContinuousOn B J ∧
        (∀ t ∈ J, ∀ i y, |ρ t i y| ≤ Mcap) ∧ (∀ t ∈ J, ∀ y, |schwartzDriftDivergence (ρ t) y| ≤ Bcap) ∧
        (∀ t ∈ J, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
          (𝓕 (Diff t v) : Packet) ξ =
            ((ν * (-affineMetricDiffusionSymbol (affineEuclideanFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ) ∧
        (∀ t v, (B t).adjoint v = Diff t v + P (L
          (-(G t).adjoint ((S t).adjoint (L (P v))) + (G t).adjoint ((R t).adjoint (L (P v)))))) ∧
        (∀ t ∈ J, ∀ v ∈ annularEuclideanSolenoidalBand K,
          κ * ‖affineFramePacketDualMetric (F t) v‖ ^ 2 ≤
            ⟪affineFramePacketDualMetric (F t) v,
              affineFramePacketDualMetric (F t) ((B t).adjoint v + (S t).adjoint v)⟫_ℝ) ∧
        ∀ φ ∈ annularEuclideanSolenoidalBand K, ∃ z : ℝ → Packet, z b = φ ∧
          (∀ t ∈ J, HasDerivWithinAt z ((B t).adjoint (z t)) J t) ∧
          (∀ t ∈ J, z t ∈ annularEuclideanSolenoidalBand K) ∧
          (∀ t ∈ J, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
            Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4700000 in
/-- The cutoff-dependent scale threshold gives a generator at the canonical
    backward rate, which can be fixed before choosing the drift cutoff. -/
theorem SolvesOn.exists_periodicAffine_heatFloor_cellWidth_backwardAdjoint_at_canonical_rate_with_gap
    {T ν E D W rad rout : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hE : 0 ≤ E) (hD : 0 ≤ D) (hW : 0 < W)
    (hRad : 0 < rad) (hRout : 0 ≤ rout)
    (χ₀ : Space → ℝ) (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₀c : HasCompactSupport χ₀) (hχ₀₁ : ∀ y, |χ₀ y| ≤ 1)
    {K : Set V} (hK : IsCompact K) (hInner : ∀ ξ ∈ K, rad ≤ ‖ξ‖) (hOuter : ∀ ξ ∈ K, ‖ξ‖ ≤ rout)
    (C : Packet →L[ℝ] Packet) (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    let κ := periodicAffineCellWidthAdjointRate ν E rad
    0 < κ ∧ ∃ Λ ≥ (1 : ℝ), PeriodicAffineCellWidthBackwardAdjointWithGap T ν E D W u χ₀ hK C κ Λ := by
  intro κ
  obtain ⟨M₀, hM₀, B₀, hB₀, hCoefficients⟩ :=
    hu.exists_cellWidth_drift_caps hν.le hE hD hW χ₀ hχ₀ hχ₀c hχ₀₁
  let E₀ := 1 + ‖chart.symm.toContinuousLinearMap‖ * E * ‖chart.toContinuousLinearMap‖
  have hE₀ : 0 < E₀ := by dsimp only [E₀]; positivity
  have hMetricGap := @exists_cellWidth_metric_gap ν E₀ rad B₀ hν hE₀ hRad
  obtain ⟨hκ, Λ, hΛ, hBudget⟩ := hMetricGap
  refine ⟨hκ, Λ, hΛ, ?_⟩
  intro scale hscale M hM hcut a b hab origin center F J clock hTime hChart hFrame cut hχ hc ρ Fprime
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L S R G
  let q : ℝ := scale
  have hq₁ : 1 ≤ q := hΛ.trans hscale
  have hq : 0 < q := zero_lt_one.trans_le hq₁
  let Mcap := M₀ * q ^ (17 / 18 : ℝ)
  let Bcap := B₀ * q ^ (-(1 / 18 : ℝ))
  have hMcap : 0 ≤ Mcap := by dsimp only [Mcap]; positivity
  have hBcap : 0 ≤ Bcap := by dsimp only [Bcap]; positivity
  have hgap : (κ + Bcap / 2) * E₀ ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * rad ^ 2) :=
    hBudget q hscale
  have hρ : ContinuousOn ρ J :=
    hu.periodicLowFrequencyChart_cutoffTaylor_continuousOn hν.le hM hab scale center F hTime hChart cut hχ hc
  have hCoeffs (t : ℝ) (ht : t ∈ J) :=
    hCoefficients (clock t) (hTime ht) scale hq₁ M hM hcut (F t) (hFrame t ht).1 (hFrame t ht).2 (center t) hχ hc
  have hFrameData := @SolvesOn.periodicLowFrequencyChart_frame_regularity T ν origin M a b u₀ u p
    hu hν.le hM hab scale center F hTime hChart
  obtain ⟨hFderiv, hFc, hFi, hFp, hInv⟩ := hFrameData
  have hJetData := @exists_cellWidth_frameJet_bound a b Fprime hFp
  obtain ⟨jet, hJet₀, hJet⟩ := hJetData
  let A (t : ℝ) := euclideanPressureFrame (F t)
  have hEuclid (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E) :
      ‖(euclideanPressureFrame e).toContinuousLinearMap‖ ≤ E₀ :=
    (norm_euclideanPressureFrame_le e).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))
  have hA (t : ℝ) (ht : t ∈ J) : ‖(A t).toContinuousLinearMap‖ ≤ E₀ := hEuclid (F t) (hFrame t ht).1
  have hAi (t : ℝ) (ht : t ∈ J) : ‖(A t).symm.toContinuousLinearMap‖ ≤ E₀ :=
    hEuclid (F t).symm (hFrame t ht).2
  obtain ⟨B, Diff, _, hSym, hFormula, hB, hBand, hGap⟩ :=
    @exists_affineMetric_uniformClass_corrected_generator K hK J rad E₀ ν κ Mcap Bcap
      A hInv F Fprime hFc hFi hFp ρ hρ
      hMcap hBcap (fun t ht => (hCoeffs t ht).1) (fun t ht => (hCoeffs t ht).2)
      hRad.le hE₀ hν.le hA hInner hgap E₀ rout E E jet hE₀.le hRout hE hE hJet₀ hAi hOuter
      (fun t ht => (hFrame t ht).1) (fun t ht => (hFrame t ht).2) hJet C hC
  refine ⟨B, Diff, Mcap, Bcap, hMcap, hBcap, hB, (fun t ht => (hCoeffs t ht).1),
    (fun t ht => (hCoeffs t ht).2), ?_, ?_, hGap, ?_⟩
  · exact hSym
  · intro t v
    let N : Packet →L[ℝ] Packet := (G t).adjoint
    let x : Packet := (R t).adjoint (L (P v))
    let y : Packet := (S t).adjoint (L (P v))
    have hOrder : N (x - y) = -(N y) + N x := (map_sub N x y).trans (sub_eq_neg_add _ _)
    exact (hFormula t v).trans (congrArg (fun q => Diff t v + P (L q)) hOrder)
  · obtain ⟨_, _, _, _, _, _, hAdjoint⟩ := exists_annular_solenoidal_dualMetricGalerkin_continuum hK
    intro φ hφ
    obtain ⟨z, _, hz, hDeriv, hzBand, _, _, _, _, hDecay, _⟩ :=
      hAdjoint hab hκ B hB hBand F Fprime hFderiv hGap 1 φ hφ
    exact ⟨z, hz, hDeriv, hzBand, hDecay⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4700000 in
/-- The original canonical-rate entry, with the same adjoint on its actual chart. -/
theorem SolvesOn.exists_periodicAffine_heatFloor_cellWidth_backwardAdjoint_at_canonical_rate
    {T ν E D W rad rout : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hE : 0 ≤ E) (hD : 0 ≤ D) (hW : 0 < W)
    (hRad : 0 < rad) (hRout : 0 ≤ rout)
    (χ₀ : Space → ℝ) (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₀c : HasCompactSupport χ₀) (hχ₀₁ : ∀ y, |χ₀ y| ≤ 1)
    {K : Set V} (hK : IsCompact K) (hInner : ∀ ξ ∈ K, rad ≤ ‖ξ‖) (hOuter : ∀ ξ ∈ K, ‖ξ‖ ≤ rout)
    (C : Packet →L[ℝ] Packet) (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    let κ := periodicAffineCellWidthAdjointRate ν E rad
    0 < κ ∧ ∃ Λ ≥ (1 : ℝ), PeriodicAffineCellWidthBackwardAdjoint T ν E D W u χ₀ hK C κ Λ := by
  have hData := @SolvesOn.exists_periodicAffine_heatFloor_cellWidth_backwardAdjoint_at_canonical_rate_with_gap
    T ν E D W rad rout u₀ u p hu hν hE hD hW hRad hRout χ₀ hχ₀ hχ₀c hχ₀₁ K hK hInner hOuter C hC
  obtain ⟨hκ, Λ, hΛ, hGenerator⟩ := hData
  refine ⟨hκ, Λ, hΛ, ?_⟩
  intro scale hscale M hM hCut a b hab origin center F J clock hTime hChart hFrame cut hχ hc ρ Fprime
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L S R G
  obtain ⟨A, Diff, Mcap, Bcap, hMcap, hBcap, hA, hρ, hdiv, hSym, hFormula, _, hAdj⟩ :=
    hGenerator scale hscale M hM hCut a b hab origin center F hTime hChart hFrame hχ hc
  exact ⟨A, Diff, Mcap, Bcap, hMcap, hBcap, hA, hρ, hdiv, hSym, hFormula, hAdj⟩


/-- The physical-width cutoff generator supplies a positive backward rate
    and a common scale threshold before the chart and terminal packet. -/
theorem SolvesOn.exists_periodicAffine_heatFloor_cellWidth_backwardAdjoint
    {T ν E D W rad rout : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hE : 0 ≤ E) (hD : 0 ≤ D) (hW : 0 < W)
    (hRad : 0 < rad) (hRout : 0 ≤ rout)
    (χ₀ : Space → ℝ) (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₀c : HasCompactSupport χ₀) (hχ₀₁ : ∀ y, |χ₀ y| ≤ 1)
    {K : Set V} (hK : IsCompact K) (hInner : ∀ ξ ∈ K, rad ≤ ‖ξ‖) (hOuter : ∀ ξ ∈ K, ‖ξ‖ ≤ rout)
    (C : Packet →L[ℝ] Packet) (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    ∃ κ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), PeriodicAffineCellWidthBackwardAdjoint T ν E D W u χ₀ hK C κ Λ := by
  have hAdjoint := @SolvesOn.exists_periodicAffine_heatFloor_cellWidth_backwardAdjoint_at_canonical_rate
    T ν E D W rad rout u₀ u p hu hν hE hD hW hRad hRout χ₀ hχ₀ hχ₀c hχ₀₁ K hK hInner hOuter C hC
  exact ⟨periodicAffineCellWidthAdjointRate ν E rad, hAdjoint.1, hAdjoint.2⟩

#print axioms SolvesOn.exists_periodicAffine_heatFloor_cellWidth_backwardAdjoint_at_canonical_rate_with_gap

#print axioms SolvesOn.exists_periodicAffine_heatFloor_cellWidth_backwardAdjoint_at_canonical_rate
#print axioms SolvesOn.exists_periodicAffine_heatFloor_cellWidth_backwardAdjoint

end NavierStokes
