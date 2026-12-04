import PeriodicAffineMetricLeakageFamilyBound
import PeriodicAffineMetricLeakageFamilyContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- One regular cutoff chart and bounded continuous adjoints give
    continuous metric-leakage works with a common norm bound. -/
theorem SolvesOn.exists_periodicAffine_metricLeakage_family_work_bound
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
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
    {D Z : ℝ} (hcoeff : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ D)
    (hz : ∀ i, ContinuousOn (z i) (Icc a b))
    (hzbound : ∀ i t, t ∈ Icc a b → ‖z i t‖ ≤ Z) :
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
    let leak (i : ι) (t : ℝ) :=
      ⟪S t (U t - G t (U t)), w i t⟫_ℝ + ⟪S t (G t (U t - P (U t))), w i t⟫_ℝ -
      ⟪U t - G t (U t), (drift t).adjoint (w i t)⟫_ℝ -
      ⟪G t (U t - P (U t)), (drift t).adjoint (w i t)⟫_ℝ -
      ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (s t - C (P (U t)))), w i t⟫_ℝ
    ∃ B ≥ (0 : ℝ), (∀ i, ContinuousOn (leak i) (Icc a b)) ∧
      ∀ i t, t ∈ Icc a b → ‖leak i t‖ ≤ B := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S q drift w leak
  have hwork : ∀ i, ContinuousOn (leak i) (Icc a b) :=
    hu.continuousOn_periodicAffine_metricLeakage_family hK hν hM hab scale F center hclock hchart
      χ hχ hc C U s z hU hs hz
  obtain ⟨R, hR, hbound⟩ := hu.exists_periodicAffine_metricLeakage_family_bound hK hν hM hab
    scale F center hclock hchart χ hχ hc C U s z hU hs hcoeff hzbound
  let B := (R * R + R * R) * ((R + R * R) + R * (R + R * R)) +
    (R * ((9 * (2 * Real.pi) * R) * (R + R * (R * R)))) * R
  have hR0 : 0 ≤ R := by linarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpoint (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : ‖leak i t‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact hbound i t ht
  exact ⟨B, hB, hwork, hpoint⟩

end NavierStokes
