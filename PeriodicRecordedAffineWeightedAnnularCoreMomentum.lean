import PeriodicRecordedAffineWeightedAnnularPacket
import PeriodicRecordedAffineWeightedAnnularSourcePackets

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- Use the moving Fourier symbol and its derivative on the same
    normalized chart as the localized packet momentum. -/
noncomputable def WeightedAnnularCutoffChart.ofSampledSymbol
    (ν M : ℝ) (scale : ℝˣ) (origin t : ℝ) (F : ℝ → Space ≃L[ℝ] Space)
    (center : ℝ → Space) (O : Finset WaveVector) (m : V → ℝ) (χ : V → ℝ) (u : Velocity) :
    WeightedAnnularCutoffChart :=
  let clock := physicalTime scale origin
  let σ := (scale : ℝ)⁻¹ ^ 2
  let low (r : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock r))
  let F' (r : ℝ) := σ • (fderiv ℝ (low r) (center r)).comp (F r).toContinuousLinearMap
  { viscosity := ν
    lowRadius := M
    scale := scale
    origin := origin
    time := t
    modes := O
    weight := fun r => periodicAffineAnnularSymbolSample scale (F r) m
    weightRate := fun r => periodicAffineAnnularSymbolSampleRate scale (F r) (F' r) m
    frame := F
    center := center
    cutoff := χ
    velocity := u }

set_option maxHeartbeats 2000000 in
/-- The sampled weighted velocity path and its actual momentum derivative
    supply the signed source packets at every time of a regular chart
    interval. -/
theorem SolvesOn.exists_periodicSampledAnnular_coreMomentum
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (O : Finset WaveVector) (hO : ∀ k, -k ∈ O ↔ k ∈ O)
    (m : V → ℝ) (hm : ContDiff ℝ 1 m) (hmeven : ∀ ξ, m (-ξ) = m ξ)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
    ∃ U G : ℝ → Packet, ContinuousOn G (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity ((d t).slice (chart y))) ∧
      (∀ t ∈ Icc a b, HasDerivAt U (G t) t ∧ Nonempty (WeightedAnnularCoreSourcePackets (d t) (U t) (G t))) := by
  intro d
  obtain ⟨U, G, hG, hUrep, hGrep, hDeriv⟩ :=
    hu.exists_periodicSampledAnnular_cutoff_packet_momentum hν hM hab scale F center
      hclock hchart O m hm χ hχ.continuous hc
  have hU (t : ℝ) (ht : t ∈ Icc a b) :
      ∀ᵐ y ∂vol, U t y = complexAffineVelocity ((d t).slice (chart y)) :=
    hUrep t ht
  refine ⟨U, G, hG, hU, fun t ht => ⟨hDeriv t ht, ?_⟩⟩
  have hG' : ∀ᵐ y ∂vol, G t y = complexAffineVelocity ((d t).momentum (chart y, t)) :=
    hGrep t ht
  exact SolvesOn.exists_weightedAnnularCoreSourcePackets (d t) hu (hclock ht) hO
    (periodicAffineAnnularSymbolSample_even scale (F t) m hmeven) hχ hc (U t) (G t) (hU t ht) hG'

/-- The pure pressure packet contributes zero to the ninth sector after
    the input-side Leray projection. The cutoff-shell pressure pairing is
    carried by the shell packet. -/
theorem WeightedAnnularCoreSourcePackets.maskedPressure_eq_zero
    {d : WeightedAnnularCutoffChart} {U G : Packet} (s : WeightedAnnularCoreSourcePackets d U G)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (m : ℕ) :
    movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet d.vectorFrame m
      (affineMomentumSnapshot s.pressure) = 0 := by
  have hP := affinePressureSnapshotCLM_eq_zero d.vectorFrame s.pressure (s.pressureCoordinate d.vectorFrame)
  simp only [movingProjectedNegativeBesselAntiWick, ContinuousLinearMap.comp_apply, hP, map_zero]

#print axioms SolvesOn.exists_periodicSampledAnnular_coreMomentum
#print axioms WeightedAnnularCoreSourcePackets.maskedPressure_eq_zero

end NavierStokes
