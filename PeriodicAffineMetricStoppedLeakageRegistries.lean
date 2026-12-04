import PeriodicAffineNamedMetricLeakageRegistries
import AffineDualMetricFamilyUniformBound
import PeriodicLowCutoffUniformChartCoefficients
import ContinuousWorkFamilyRestartRegistries

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- Stopped-chart Hessian and dual-metric decay estimates yield finite
    metric-leakage records for every charged restarted interval. -/
theorem SolvesOn.exists_periodicAffine_metricLeakage_stopped_family_registries
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν M origin a b ε δ frontier : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (hε : 0 < ε) (hδ : 0 < δ) (hgap : 2 * ε < frontier)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet) (U s : ℝ → Packet) (z : ι → ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t))
    {H Rcut Kcut κ E : ℝ} (hH : 0 ≤ H) (hRcut : 0 ≤ Rcut) (hKcut : 0 ≤ Kcut)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ Kcut)
    (hsupp : tsupport χ ⊆ Metric.closedBall (0 : V) Rcut)
    (hessian : ∀ t ∈ Icc a b, ∀ y ∈ Metric.closedBall (0 : V) Rcut,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale (F t)
        (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))) (center t))) y‖ ≤ H)
    (hκ : 0 ≤ κ) (hE : 0 ≤ E)
    (hframe : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ E)
    (φ : ι → Packet) (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hz : ∀ i, ContinuousOn (z i) (Icc a b))
    (hdecay : ∀ i t, t ∈ Icc a b → ‖affineFramePacketDualMetric (F t) (z i t)‖ ≤
      Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) (φ i)‖) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap)
    let q (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, physicalTime scale origin t))
    let drift (t : ℝ) := affineCompactBandDrift hK C (q t)
    let w (i : ι) (t : ℝ) := L (z i t)
    let leak := affineMetricLeakageFamilyTrace P C G S drift U s w q
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, leak j τ| →
          ∃ i : labels, ∃ v ∈ anchors i, ∃ q ∈ Ioo r t, (v, q) ∈ records i ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, leak j τ| := by
  have hcoeff := hu.periodicLowCutoff_coefficients_uniform_on_chart scale F center hclock
    χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp hessian
  have hzbound := (affineDualMetric_family_uniform_bound hab hκ hE F z φ hφ hframe hdecay).2
  exact hu.exists_periodicAffine_namedMetricLeakage_family_registries hK hν hM hab hε hδ hgap
    scale F center hclock hchart χ hχ hc C U s z hU hs hcoeff hz hzbound

end NavierStokes
