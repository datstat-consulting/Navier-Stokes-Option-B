import PeriodicAffineCutoffProjectedCoordinate
import AffineBandDriftGeneratorLeakage
import AffineBandDriftMatrixBridge

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxHeartbeats 6000000 in
/-- The annular generator's metric-conjugated drift is the band part of
    the actual cutoff one-form transport, with the off-band part retained. -/
theorem SolvesOn.exists_periodicOneForm_generatorDrift_leakage
    {K : Set V} (hK : IsCompact K) {T ν τ origin M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W (x : Space) := affineOneForm clock center B u (x, τ)
    let cutoffW (x : Space) := χ (chart.symm x) • W x
    let low := parabolicAffineRemainderDrift scale (F τ)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock τ))) (center τ)
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F τ) (center τ)
      (fun x => u (x, clock τ))
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (f : 𝓢(V, C³)) (z : Packet),
      (∀ y, f y = complexAffineVelocity (cutoffW (chart y))) ∧
      (∀ y, schwartzDriftTransport q f y = complexAffineVelocity
        (fderiv ℝ cutoffW (chart y) (χ y • low (chart y)))) ∧
      RepresentsFourierSobolev 1 (f.toLp 2 (volume : Measure V)) z ∧
      RepresentsFourierSobolev 1 (f.toLp 2 (volume : Measure V) - P (f.toLp 2 (volume : Measure V)))
        (z - C (P (f.toLp 2 (volume : Measure V)))) ∧
      P ((schwartzDriftTransport q f).toLp 2 (volume : Measure V)) =
        P (affineMatrixLpLift (affineFrameInverseTranspose (F τ)).symm.toContinuousLinearMap
          (physicalBesselSchwartzDrift 1 le_rfl q
            (C (affineFramePacketMetric (F τ) (P (f.toLp 2 (volume : Measure V))))))) +
        P (physicalBesselSchwartzDrift 1 le_rfl q (z - C (P (f.toLp 2 (volume : Measure V))))) := by
  intro clock B W cutoffW low q
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  obtain ⟨f, C₀, z, hf, htransport, _hC₀, hz, _htail, _heq⟩ :=
    hu.exists_periodicOneForm_projectedCutoffDrift_coordinate hK scale center F ht χ hχ hc
  obtain ⟨htail, heq⟩ := compactBand_physicalDrift_leakage_for_coordinate hK C hC
    q (f.toLp 2 (volume : Measure V)) z hz
  have hband : P (f.toLp 2 (volume : Measure V)) ∈ packetFourierBand K :=
    (packetFourierBand K).starProjection_apply_mem _
  have hmatrix := affineMetricBandDrift_eq_physical C hC (F τ) q (P (f.toLp 2 (volume : Measure V))) hband
  refine ⟨f, z, hf, htransport, hz, htail, ?_⟩
  rw [← physicalBesselSchwartzDrift_apply_schwartz le_rfl q f hz, heq, hmatrix]

end NavierStokes
