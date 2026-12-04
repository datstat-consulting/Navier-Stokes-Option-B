import AffinePeriodicStoppedInputs
import PeriodicLowCutoffMetricChartStretch
import PeriodicLowCutoffChartContinuity
import AffineStoppedContinuumDriftWork

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- The periodic cutoff remainder supplies both transport and its
    Jacobian stretch. Their Hessian-controlled work is charged to the
    diffusion gap in the annular continuum adjoint. -/
theorem SolvesOn.exists_periodicLowFrequency_cutoff_chartStretch_continuum
    {K : Set V} (hK : IsCompact K) {T ν origin M a b radius E κ H Rcut Kcut L I : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (hκ : 0 < κ) (scale : ℝˣ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (hL : 0 ≤ L) (hI : 0 ≤ I)
    (hLbound : ∀ t ∈ Icc a b, ‖affineMatrixLpLift (complexAffineOperator (F t).toContinuousLinearMap)‖ ≤ L)
    (hIbound : ∀ t ∈ Icc a b, ‖affineMatrixLpLift (complexAffineOperator (F t).symm.toContinuousLinearMap)‖ ≤ I)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hH : 0 ≤ H) (hRcut : 0 ≤ Rcut) (hKcut : 0 ≤ Kcut)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ Kcut)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rcut)
    (hessian : ∀ t ∈ Icc a b, ∀ y ∈ Metric.closedBall (0 : V) Rcut,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale (F t)
        (periodicLowFrequencyVelocity M (fun z => u (z, physicalTime scale origin t)))
        (center t))) y‖ ≤ H)
    (hradius : 0 ≤ radius) (hE : 0 < E)
    (hframe : ∀ t ∈ Icc a b, ‖(euclideanPressureFrame (F t)).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, radius ≤ ‖ξ‖)
    (hgapBudget : (κ + L * (9 * (H * Rcut + Kcut * (H * Rcut ^ 2))) * I + 3 * ((H * Rcut ^ 2) * Kcut) / 2) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * radius ^ 2))
    (padding : ℝ) (φ : Packet) (hφ : φ ∈ packetFourierBand K) :
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun z => u (z, physicalTime scale origin t))
    let R (t : ℝ) := affineMetricChartDriftGradientStretch (F t) (ρ t)
    let F' (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap
    let A (t : ℝ) := euclideanPressureFrame (F t)
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet)
      (B D Tdrift : ℝ → Packet →L[ℝ] Packet) (Ccoord : Packet →L[ℝ] Packet)
      (z : ℝ → Packet) (w : ℕ → ℝ → Packet),
      (∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (Ccoord v)) ∧
      (∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂(volume : Measure V),
        (𝓕 (D t v) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ) ∧
      (∀ t v, Tdrift t v = affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
        (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (Ccoord (affineFramePacketMetric (F t) v)))) ∧
      (∀ t v, (B t).adjoint v = P (D t (P v) +
        affineFramePacketStretch (F t) (F' t) (P v) + Tdrift t (P v) + R t (P v))) ∧
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧ (∀ n, Vn n ≤ packetFourierBand K) ∧
      (∀ v, Tendsto (fun n => Q n v) atTop (𝓝 v)) ∧ ContinuousOn B (Icc a b) ∧
      z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((B t).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, z t ∈ packetFourierBand K) ∧
      (∀ n, w n b = Q n φ) ∧
      (∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
        ((hilbertPaddedGalerkinOperator (Q n) (B t) padding).adjoint (w n t)) (Icc a b) t) ∧
      (∀ n t, t ∈ Icc a b → w n t ∈ Vn n) ∧
      TendstoUniformlyOn w z atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, ‖affineFramePacketMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) φ‖) ∧
      (∫ t in a..b, ‖affineFramePacketMetric (F t) (z t)‖ ^ 2) ≤
        ‖affineFramePacketMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  intro ρ R F' A
  have hρ : ContinuousOn ρ (Icc a b) :=
    hu.periodicLowFrequencyChart_cutoffTaylor_continuousOn hν hM hab scale center F hclock hchart χ hχ hc
  have hbounds (t : ℝ) (ht : t ∈ Icc a b) :=
    hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian (hclock ht) scale (F t) (center t)
      χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp (hessian t ht)
  have hbound (t : ℝ) (ht : t ∈ Icc a b) := (hbounds t ht).1
  have hdiv (t : ℝ) (ht : t ∈ Icc a b) := (hbounds t ht).2
  obtain ⟨hFderiv, hF, hFinv, hF', hAinv⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  obtain ⟨hR, hwork⟩ := hu.periodicLowFrequencyChart_cutoffChartGradientStretch_properties
    hν hM hab scale center F hclock hchart hL hI hLbound hIbound χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp hessian
  have hRwork (t : ℝ) (ht : t ∈ Icc a b) (v : Packet) (_hv : v ∈ packetFourierBand K) := hwork t ht v
  obtain ⟨Q, Vn, B, D, Tdrift, Ccoord, z, w, hrep, hsymbol, _hsch, hTformula, hformula,
    hfinite, hV, hQ, hB, hzterm, hz, hzband, hwterm, hw, hwV, hconv, hdecay, hsquare⟩ :=
      exists_stopped_affineMetricGalerkin_continuum_with_drift_work hK hab hκ A hAinv F F' hFderiv hF hFinv hF'
        ρ hρ (mul_nonneg hH (sq_nonneg _)) (by positivity : 0 ≤ 3 * ((H * Rcut ^ 2) * Kcut))
        hbound hdiv R hR hRwork hradius hE hν hframe hbandRadius hgapBudget padding φ hφ
  exact ⟨Q, Vn, B, D, Tdrift, Ccoord, z, w, hrep, hsymbol, hTformula, hformula, hfinite, hV, hQ, hB,
    hzterm, hz, hzband, hwterm, hw, hwV, hconv, hdecay, hsquare⟩

end NavierStokes
