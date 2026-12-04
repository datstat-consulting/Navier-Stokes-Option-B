import PeriodicAffineCutoffDriftTransposition
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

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

set_option maxHeartbeats 7000000 in
/-- A real band-limited test transposes the actual cutoff Taylor drift,
    retaining both the cutoff divergence and off-band leakage. -/
theorem SolvesOn.exists_periodicOneForm_projectedDrift_weakPairing
    {K : Set V} (hK : IsCompact K) {T ν τ origin M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (Φ : V → Space) (v : Packet) (hvband : v ∈ packetFourierBand K)
    (hv : ∀ᵐ y ∂vol, v y = complexAffineVelocity (Φ y))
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
      RepresentsFourierSobolev 1 (f.toLp 2 vol) z ∧
      (∫ y : V, dotVelocity (Φ y) (fderiv ℝ cutoffW (chart y) (χ y • low (chart y)))) =
        -⟪f.toLp 2 vol, P (physicalBesselSchwartzDrift 1 le_rfl q (C (P v)))⟫_ℝ -
         ⟪f.toLp 2 vol, P (schwartzRealL2Multiplier (schwartzDriftDivergence q) (P v))⟫_ℝ +
         ⟪P (physicalBesselSchwartzDrift 1 le_rfl q (z - C (P (f.toLp 2 vol)))), v⟫_ℝ := by
  intro clock A W cutoffW low q hbound hdiv
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨f, z, hf, htransport, hz, hpair⟩ :=
    hu.exists_periodicOneForm_cutoffDrift_transposition hK scale center F ht χ hχ hc C hC hD hB hbound hdiv
  refine ⟨f, z, hf, hz, ?_⟩
  let t : Packet := (schwartzDriftTransport q f).toLp 2 vol
  have hphysical : (∫ y : V, dotVelocity (Φ y)
      (fderiv ℝ cutoffW (chart y) (χ y • low (chart y)))) = ⟪t, v⟫_ℝ := by
    change (∫ y : V, dotVelocity (Φ y)
      (fderiv ℝ cutoffW (chart y) (χ y • low (chart y)))) = (⟪t, v⟫_ℂ).re
    rw [L2.inner_def]
    calc
      _ = ∫ y : V, (⟪t y, v y⟫_ℂ).re := by
        apply integral_congr_ae
        filter_upwards [(schwartzDriftTransport q f).coeFn_toLp 2 vol, hv] with y hty hvy
        change dotVelocity (Φ y) (fderiv ℝ cutoffW (chart y) (χ y • low (chart y))) =
          (⟪t y, v y⟫_ℂ).re
        rw [hty, htransport y, hvy, re_inner_complexAffineVelocity]
      _ = _ := integral_re (𝕜 := ℂ) (L2.integrable_inner t v)
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hPv : P v = v := (Submodule.starProjection_eq_self_iff).2 hvband
  have hproj : ⟪P t, v⟫_ℝ = ⟪t, v⟫_ℝ := by
    calc
      _ = ⟪P.adjoint t, v⟫_ℝ := by rw [hPadj]
      _ = ⟪t, P v⟫_ℝ := ContinuousLinearMap.adjoint_inner_left P v t
      _ = _ := by rw [hPv]
  rw [hphysical, ← hproj]
  exact hpair v

end NavierStokes
