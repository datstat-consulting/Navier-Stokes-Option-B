import PeriodicAffineCutoffProjectedCoordinate
import AffineBandDriftTransposition

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- The actual periodic cutoff one-form has a projected transport pairing
    with both cutoff-divergence and off-band leakage kept explicitly. -/
theorem SolvesOn.exists_periodicOneForm_cutoffDrift_transposition
    {K : Set V} (hK : IsCompact K) {T ν τ origin M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) :
    let clock := physicalTime scale origin
    let A := parabolicFrame (fun _ => scale) F
    let W (x : Space) := affineOneForm clock center A u (x, τ)
    let cutoffW (x : Space) := χ (chart.symm x) • W x
    let low := parabolicAffineRemainderDrift scale (F τ)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock τ))) (center τ)
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F τ) (center τ)
      (fun x => u (x, clock τ))
    (∀ i y, |q i y| ≤ D) → (∀ y, |schwartzDriftDivergence q y| ≤ B) →
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (f : 𝓢(V, C³)) (z : Packet),
      (∀ y, f y = complexAffineVelocity (cutoffW (chart y))) ∧
      (∀ y, schwartzDriftTransport q f y = complexAffineVelocity
        (fderiv ℝ cutoffW (chart y) (χ y • low (chart y)))) ∧
      RepresentsFourierSobolev 1 (f.toLp 2 (volume : Measure V)) z ∧
      ∀ v : Packet,
        ⟪P ((schwartzDriftTransport q f).toLp 2 (volume : Measure V)), v⟫_ℝ =
          -⟪f.toLp 2 (volume : Measure V), P (physicalBesselSchwartzDrift 1 le_rfl q (C (P v)))⟫_ℝ -
           ⟪f.toLp 2 (volume : Measure V), P (schwartzRealL2Multiplier (schwartzDriftDivergence q) (P v))⟫_ℝ +
           ⟪P (physicalBesselSchwartzDrift 1 le_rfl q (z - C (P (f.toLp 2 (volume : Measure V))))), v⟫_ℝ := by
  intro clock A W cutoffW low q hbound hdiv
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨f, C₀, z, hf, htransport, _hC₀, hz, _htail, _heq⟩ :=
    hu.exists_periodicOneForm_projectedCutoffDrift_coordinate hK scale center F ht χ hχ hc
  refine ⟨f, z, hf, htransport, hz, ?_⟩
  intro v
  have h := compactBand_physicalDrift_transposition hK C hC q hD hB hbound hdiv
    (f.toLp 2 (volume : Measure V)) z v hz
  rw [physicalBesselSchwartzDrift_apply_schwartz le_rfl q f hz] at h
  exact h

end NavierStokes
