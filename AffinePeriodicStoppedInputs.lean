import AffinePeriodicFrameRegularity
import AffineLowStrainWork

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- The periodic low-frequency chart and its strain frontier give the
    frame regularity and metric work estimate used by the annular stage. -/
theorem SolvesOn.periodicLowFrequencyChart_stopped_annular_inputs
    {K : Set V} {T ν origin M r s C η E loss : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s)
    (scale : ℝˣ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc r s))
    (R : ℝ → Packet →L[ℝ] Packet) (strain : ℝ → ℝ)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hE : 0 ≤ E)
    (hstrain : ∀ t ∈ Icc r s, |strain t| ≤ η)
    (hmetric : ∀ t ∈ Icc r s, ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ ≤ E)
    (hwork : ∀ t ∈ Icc r s, ∀ v ∈ packetFourierBand K,
      -(C * (strain t) ^ 2 * ‖v‖ ^ 2) ≤
        ⟪affineFramePacketMetric (F t) v, affineFramePacketMetric (F t) (R t v)⟫_ℝ)
    (hbudget : C * η ^ 2 * E ^ 2 ≤ loss) :
    let F' (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap
    (∀ t ∈ Icc r s, HasDerivWithinAt (fun q => (F q).toContinuousLinearMap) (F' t) (Icc r s) t) ∧
    ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc r s) ∧
    ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc r s) ∧
    ContinuousOn F' (Icc r s) ∧
    ContinuousOn (fun t => (euclideanPressureFrame (F t)).symm.toContinuousLinearMap) (Icc r s) ∧
    ∀ t ∈ Icc r s, ∀ v ∈ packetFourierBand K,
      -(loss * ‖affineFramePacketMetric (F t) v‖ ^ 2) ≤
        ⟪affineFramePacketMetric (F t) v, affineFramePacketMetric (F t) (R t v)⟫_ℝ := by
  intro F'
  obtain ⟨hderiv, hF, hFinv, hF', hAinv⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hrs scale center F hclock hchart
  have hRwork := affineMetric_work_bound_of_lowStrain hC hη hE F R strain hstrain hmetric hwork hbudget
  exact ⟨hderiv, hF, hFinv, hF', hAinv, hRwork⟩

end NavierStokes
