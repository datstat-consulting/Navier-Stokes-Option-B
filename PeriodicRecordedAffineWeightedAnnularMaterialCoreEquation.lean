import PeriodicRecordedAffineWeightedAnnularCoreCommutator
import PeriodicRecordedAffineWeightedAnnularFirstResidualBound

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 3900000 in
set_option maxRecDepth 3200 in
/-- On the sampled weighted annular path, the two material derivatives come
    from the actual masked and unmasked paths on the same chart interval.
    The continuous order-one coordinate is the one used in the commutator. -/
theorem SolvesOn.exists_periodicSampledAnnular_materialCoreEquation
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p₀ : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p₀) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (hvol : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (O : Finset WaveVector) (hO : ∀ k, -k ∈ O ↔ k ∈ O)
    (m : V → ℝ) (hm : ContDiff ℝ 1 m) (hmeven : ∀ ξ, m (-ξ) = m ξ)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (P : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (n : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) :
    let J := Icc a b
    let E (t : ℝ) := F (projIcc a b hab t)
    let A (t : ℝ) := affineEuclideanFrame (E t)
    let D (t : ℝ) := affineFrameInverseTranspose (E t)
    let hdet (t : ℝ) : LinearMap.det (A t).toLinearEquiv.toLinearMap = 1 :=
      (det_affineEuclideanFrame_eq _).trans (hvol _ (projIcc a b hab t).property)
    let toReference (t : ℝ) := affinePacketCovectorPullback (A t).symm
      (affine_frame_det_symm_eq_one _ (hdet t)) (D t).symm
    let Q (t : ℝ) := transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (D t) n ψ hψ
    let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
    let smoothCutoff (t : ℝ) : ContDiff ℝ ∞ (d t).cutoff := hχ
    let compactCutoff (t : ℝ) : HasCompactSupport (d t).cutoff := hc
    let frameDet (t : ℝ) (ht : t ∈ J) :
        LinearMap.det (affineEuclideanFrame ((d t).frame (d t).time)).toLinearEquiv.toLinearMap = 1 :=
      (det_affineEuclideanFrame_eq (F t)).trans (hvol t ht)
    ∃ U G dU z₁ : ℝ → Packet, ContinuousOn G J ∧ ContinuousOn dU J ∧ ContinuousOn z₁ J ∧ ∀ t, ∀ ht : t ∈ J,
      (∀ᵐ y ∂vol, U t y = complexAffineVelocity ((d t).slice (chart y))) ∧
      HasDerivAt U (G t) t ∧
      RepresentsFourierSobolev 1 (U t) (z₁ t) ∧
      (∀ᵐ y ∂vol, dU t y = complexAffineVelocity ((d t).referenceMomentum y)) ∧
      HasDerivWithinAt (fun r => toReference r (U r)) (dU t) J t ∧
      HasDerivWithinAt (fun r => toReference r (Q r (U r)))
        (referenceProjectedShortTimeAntiWick n ψ hψ (dU t)) J t ∧
      ∃ s : WeightedAnnularCoreSourcePackets (d t) (U t) (G t),
        lowerFourierSobolev 1 2 (by norm_num) s.z₂ = z₁ t ∧
        ∀ {Mρ Bρ : ℝ} (hMρ : 0 ≤ Mρ) (hBρ : 0 ≤ Bρ)
          (hρ : ∀ i x, |(d t).coreDrift (smoothCutoff t) (compactCutoff t) i x| ≤ Mρ)
          (hdiv : ∀ x, |schwartzDriftDivergence ((d t).coreDrift (smoothCutoff t) (compactCutoff t)) x| ≤ Bρ),
        s.MaterialCoreEquation (smoothCutoff t) (compactCutoff t) P p ψ hψ
          (frameDet t ht) n (dU t) hMρ hBρ hρ hdiv := by
  intro J E A D hdet toReference Q d smoothCutoff compactCutoff frameDet
  obtain ⟨U, G, hG, hU, hCore⟩ :=
    hu.exists_periodicSampledAnnular_coreMomentum hν hM hab scale F center hclock hchart O hO m hm hmeven χ hχ hc
  obtain ⟨dU, hdU, hMasked⟩ :=
    hu.exists_periodicSampledAnnular_movingMask_derivative hν hM hab scale F center hclock hchart hvol
      O m hm χ (hχ.of_le (by simp)) hc n ψ hψ U hU
  have hUc : ContinuousOn U J := fun t ht => ((hCore t ht).1.continuousAt).continuousWithinAt
  obtain ⟨z₁, hz₁c, hz₁⟩ :=
    hu.exists_continuous_periodicSampledAnnular_orderOne hν.le hM hab scale F center hclock
      hchart O m hm χ hχ hc U hUc hU
  refine ⟨U, G, dU, z₁, hG, hdU, hz₁c, fun t ht => ?_⟩
  obtain ⟨hDeriv, ⟨s⟩⟩ := hCore t ht
  obtain ⟨hRate, hReference, hMove⟩ := hMasked t ht
  have packets : WeightedAnnularCoreSourcePackets (d t) (U t) (G t) := s
  have hOrderOne : lowerFourierSobolev 1 2 (by norm_num) packets.z₂ = z₁ t :=
    (packets.sobolev.lower (by norm_num)).unique (hz₁ t ht)
  have hMaterial {Mρ Bρ : ℝ} (hMρ : 0 ≤ Mρ) (hBρ : 0 ≤ Bρ)
      (hρ : ∀ i x, |(d t).coreDrift (smoothCutoff t) (compactCutoff t) i x| ≤ Mρ)
      (hdiv : ∀ x, |schwartzDriftDivergence ((d t).coreDrift (smoothCutoff t) (compactCutoff t)) x| ≤ Bρ) :
      packets.MaterialCoreEquation (smoothCutoff t) (compactCutoff t) P p ψ hψ
        (frameDet t ht) n (dU t) hMρ hBρ hρ hdiv := by
    with_reducible exact (@WeightedAnnularCoreSourcePackets.thirteenResiduals_of_materialDerivative
      (d t) (U t) (G t) packets (smoothCutoff t) (compactCutoff t) P p ψ hψ
      (frameDet t ht) n (dU t) Mρ Bρ hMρ hBρ hρ hdiv (schwartzCutoffL2 p))
  with_reducible exact ⟨hU t ht, hDeriv, hz₁ t ht, hRate, hReference, hMove, packets, hOrderOne, @hMaterial⟩

set_option maxHeartbeats 2100000 in
/-- Every sampled annular symbol and its exact rate have a common symmetric
    finite guard on the chart interval. -/
theorem SolvesOn.exists_periodicSampledAnnular_symmetricGuard
    {T ν M origin a b lo hi L I : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (hL : 0 < L) (hI : 0 < I)
    (hFrame : ∀ t ∈ Icc a b, ‖(affineEuclideanFrame (F t)).toContinuousLinearMap‖ ≤ L)
    (hInverse : ∀ t ∈ Icc a b, ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap‖ ≤ I)
    (j : ℤ) (hlo : 0 < lo) (hhi : lo ≤ hi) (m : V → ℝ) (hm : ContDiff ℝ 1 m)
    (hSupport : ∀ ξ, ξ ∉ norm ⁻¹' Icc (lo * (periodicDyadicScale j / (scale : ℝ)))
      (hi * (periodicDyadicScale j / (scale : ℝ))) → m ξ = 0)
    (χ : V → ℝ) :
    ∃ O : Finset WaveVector, (∀ k, -k ∈ O ↔ k ∈ O) ∧
      ∀ t ∈ Icc a b, ∀ k ∉ O,
        let d := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
        d.weight t k = 0 ∧ d.weightRate t k = 0 := by
  classical
  obtain ⟨O, hO⟩ := exists_periodicAffineAnnularSymbolSample_guard hscale hlo hhi hL hI j F
    (fun _ => m) (Icc a b) hFrame hInverse (fun _ _ => hSupport)
  let S : Finset WaveVector := O ∪ O.image (fun k => -k)
  have hSymm (k : WaveVector) (hk : k ∈ S) : -k ∈ S := by
    rcases Finset.mem_union.mp hk with hk | hk
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_union_left _ (by simpa only [neg_neg] using hl)
  refine ⟨S, fun k => ⟨fun hk => by simpa only [neg_neg] using hSymm (-k) hk, hSymm k⟩, ?_⟩
  intro t ht k hk d
  have hoff (s : ℝ) (hs : s ∈ Icc a b) : periodicAffineAnnularSymbolSample scale (F s) m k = 0 :=
    hO s hs k (fun h => hk (Finset.mem_union_left _ h))
  obtain ⟨hFderiv, _, _, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab.le scale center F hclock hchart
  exact ⟨hoff t ht, periodicAffineAnnularSymbolSampleRate_eq_zero_of_off_guard
    scale hab F _ hFderiv m hm k hoff ht⟩

#print axioms SolvesOn.exists_periodicSampledAnnular_materialCoreEquation
#print axioms SolvesOn.exists_periodicSampledAnnular_symmetricGuard

end NavierStokes
