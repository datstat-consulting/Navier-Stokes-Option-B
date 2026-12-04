import PeriodicAffineCutoffProjectedLeakage
import AffineSchwartzOrderOneCoordinate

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
/-- The actual cutoff one-form supplies its order-one coordinate, so the
    projected Taylor transport and its off-band leakage require no
    additional Sobolev-coordinate assumption. -/
theorem SolvesOn.exists_periodicOneForm_projectedCutoffDrift_coordinate
    {K : Set V} (hK : IsCompact K) {T ν τ origin M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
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
    ∃ (f : 𝓢(V, C³)) (C : Packet →L[ℝ] Packet) (z : Packet),
      (∀ y, f y = complexAffineVelocity (cutoffW (chart y))) ∧
      (∀ y, schwartzDriftTransport q f y = complexAffineVelocity
        (fderiv ℝ cutoffW (chart y) (χ y • low (chart y)))) ∧
      (∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) ∧
      RepresentsFourierSobolev 1 (f.toLp 2 (volume : Measure V)) z ∧
      RepresentsFourierSobolev 1 (f.toLp 2 (volume : Measure V) - P (f.toLp 2 (volume : Measure V)))
        (z - C (P (f.toLp 2 (volume : Measure V)))) ∧
      P ((schwartzDriftTransport q f).toLp 2 (volume : Measure V)) =
        P (physicalBesselSchwartzDrift 1 le_rfl q (C (P (f.toLp 2 (volume : Measure V))))) +
        P (physicalBesselSchwartzDrift 1 le_rfl q (z - C (P (f.toLp 2 (volume : Measure V))))) := by
  intro clock B W cutoffW low q
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  obtain ⟨f, C, hf, htransport, hC, hleak⟩ :=
    hu.exists_periodicOneForm_projectedCutoffDrift_leakage hK scale center F ht χ hχ hc
  let z := @schwartzOrderOneCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) f
  have hz : RepresentsFourierSobolev 1 (f.toLp 2 (volume : Measure V)) z :=
    @schwartz_represents_orderOneBesselCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) f
  obtain ⟨htail, heq⟩ := hleak z hz
  exact ⟨f, C, z, hf, htransport, hC, hz, htail, heq⟩

end NavierStokes
