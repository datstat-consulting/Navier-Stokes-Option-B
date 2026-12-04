import AffineFixedMatrixEnvelope
import AffineRaisedBundleCharge
import AffineLoweredMetricSolenoidal

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxHeartbeats 4000000 in
/-- One fixed finite packet envelope contains the lowered compressions of
    solenoidal packets and preserves the whole-bundle charge. -/
theorem exists_fixedEnvelope_solenoidal_compression_preserving_bundle_charge
    {X ι F : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : X → V ≃L[ℝ] V) (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (G : X → C³ ≃L[ℂ] C³)
    (hG : Continuous fun x => (G x).toContinuousLinearMap)
    (hGi : Continuous fun x => (G x).symm.toContinuousLinearMap)
    {E inputCap cap S d C : ℝ} (hE : 0 ≤ E) (hinputCap : 0 ≤ inputCap)
    (hcap : 0 ≤ cap) (hS : 0 < S) (hd : 0 < d) (hC : 0 < C)
    (hGnorm : ∀ x, ‖(G x).toContinuousLinearMap‖ ≤ E)
    (hGinorm : ∀ x, ‖(G x).symm.toContinuousLinearMap‖ ≤ E)
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (index : ι → X) (u : ι → Packet) (hu : ∀ i, ‖u i‖ ≤ inputCap)
    (p : 𝓢(V, ℂ)) (K : Set V) (hp : ∀ ξ ∉ K, p ξ = 0)
    (hcapSnapshot : ∀ i, ‖affineAnnularVelocity p
      (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))‖ ≤ cap) :
    let original (i : ι) := affineAnnularVelocity p
      (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))
    let raised (i : ι) := affineRaisedPacket (G (index i)) (original i)
    ∃ centers : Finset Packet, ∃ envelope : Submodule ℝ Packet, FiniteDimensional ℝ envelope ∧
      (∀ z ∈ centers, z ∈ annularSolenoidalPacketClass p ∧
        (∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 z : Packet) ξ = 0)) ∧
      (∀ z ∈ Submodule.span ℝ (↑centers : Set Packet),
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z = z) ∧
      let W := Submodule.span ℝ (↑centers : Set Packet)
      letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
      (∀ i, affineLoweredPacket (G (index i)) (W.starProjection (raised i)) ∈ envelope ∧
        affinePhysicalLeray (G (index i))
          (affineLoweredPacket (G (index i)) (W.starProjection (raised i))) =
          affineLoweredPacket (G (index i)) (W.starProjection (raised i))) ∧
      ∀ (a b : ℝ), a ≤ b → b - a ≤ S →
      ∀ (which : ℝ → ι) (B : ℝ → Packet →L[ℝ] Packet →L[ℝ] F),
        (∀ t ∈ Icc a b, ‖B t‖ ≤ C) →
        IntervalIntegrable (fun t => B t (original (which t)) (original (which t))) volume a b →
        IntervalIntegrable (fun t =>
          let j := which t
          let projected := affineLoweredPacket (G (index j)) (W.starProjection (raised j))
          B t projected projected) volume a b →
        2 * d ≤ ‖∫ t in a..b, B t (original (which t)) (original (which t))‖ →
        15 * d / 8 ≤ ‖∫ t in a..b,
          let j := which t
          let projected := affineLoweredPacket (G (index j)) (W.starProjection (raised j))
          B t projected projected‖ := by
  intro original raised
  obtain ⟨centers, hcenters, hsol, hcharge⟩ :=
    exists_framewise_solenoidal_compression_preserving_bundle_charge (F := F)
      A hdet hA G hG hGi hE hinputCap hcap hS hd hC hGnorm hGinorm m ψ hψ index u hu p K hp hcapSnapshot
  obtain ⟨envelope, hfinite, hcover⟩ := exists_fixedFiniteDimensional_lowering_envelope centers
  refine ⟨centers, envelope, hfinite, hcenters, hsol, ?_⟩
  dsimp only
  constructor
  · intro i
    let W := Submodule.span ℝ (↑centers : Set Packet)
    letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
    have hmem : W.starProjection (raised i) ∈ W := W.starProjection_apply_mem (raised i)
    exact ⟨hcover (G (index i)) (W.starProjection (raised i)) hmem,
      affineLoweredPacket_is_metric_solenoidal (G (index i)) (W.starProjection (raised i)) (hsol _ hmem)⟩
  · exact hcharge

end NavierStokes
