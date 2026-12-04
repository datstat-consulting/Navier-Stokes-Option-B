import PeriodicLowCutoffGradient
import PeriodicLowCutoffChartContinuity
import AffineMetricChartDriftStretch

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- The Jacobian stretch of the actual periodic low-frequency cutoff drift
    is continuous and has a Hessian-controlled affine metric work bound. -/
theorem SolvesOn.periodicLowFrequencyChart_cutoffChartGradientStretch_properties
    {T ν origin M a b H R K L I : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (hL : 0 ≤ L) (hI : 0 ≤ I)
    (hLbound : ∀ t ∈ Icc a b, ‖affineMatrixLpLift (complexAffineOperator (F t).toContinuousLinearMap)‖ ≤ L)
    (hIbound : ∀ t ∈ Icc a b, ‖affineMatrixLpLift (complexAffineOperator (F t).symm.toContinuousLinearMap)‖ ≤ I)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hχ₁ : ∀ y, |χ y| ≤ 1) (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (e i)| ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (hessian : ∀ t ∈ Icc a b, ∀ y ∈ Metric.closedBall (0 : V) R,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale (F t)
        (periodicLowFrequencyVelocity M (fun z => u (z, physicalTime scale origin t)))
        (center t))) y‖ ≤ H) :
    let q (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun z => u (z, physicalTime scale origin t))
    let S (t : ℝ) := affineMetricChartDriftGradientStretch (F t) (q t)
    ContinuousOn S (Icc a b) ∧
    ∀ t ∈ Icc a b, ∀ v : Packet,
      -((L * (9 * (H * R + K * (H * R ^ 2))) * I) * ‖affineFramePacketMetric (F t) v‖ ^ 2) ≤
        ⟪affineFramePacketMetric (F t) v, affineFramePacketMetric (F t) (S t v)⟫_ℝ := by
  intro q S
  obtain ⟨_, hF, hFinv, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  have hq : ContinuousOn q (Icc a b) :=
    hu.periodicLowFrequencyChart_cutoffTaylor_continuousOn hν hM hab scale center F hclock hchart χ hχ hc
  have hD : 0 ≤ H * R + K * (H * R ^ 2) := by positivity
  have hgrad (t : ℝ) (ht : t ∈ Icc a b) :=
    periodicLowCutoffTaylorCoefficients_gradient_bound_of_hessian scale M (F t) (center t)
      (fun z => u (z, physicalTime scale origin t)) χ hχ hc hH hR hK hχ₁ hχ' hsupp (hessian t ht)
  exact affineMetricChartDriftGradientStretch_properties F hF hFinv q hq hD hL hI hgrad hLbound hIbound

end NavierStokes
