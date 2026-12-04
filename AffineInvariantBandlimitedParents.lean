import AffineBandlimitedParentFamily
import AffineBandlimitedRegularity
import AffineHalfParentRegeneration

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- One charge floor, window bound, and finite envelope work for every
    admissible transported whole bundle at the fixed stage. -/
theorem exists_invariant_bandlimitedEnvelope_metric_parents
    {X ι F : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : X → V ≃L[ℝ] V) (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (G : X → C³ ≃L[ℂ] C³)
    (hG : Continuous fun x => (G x).toContinuousLinearMap)
    (hGi : Continuous fun x => (G x).symm.toContinuousLinearMap)
    {E inputCap cap C decay frontier dInitial SInitial : ℝ} (hE : 0 ≤ E) (hinputCap : 0 ≤ inputCap)
    (hcap : 0 ≤ cap) (hC : 0 < C) (hdecay : 0 < decay) (hfrontier : 0 < frontier)
    (hdInitial : 0 < dInitial) (hSInitial : 0 ≤ SInitial)
    (hGnorm : ∀ x, ‖(G x).toContinuousLinearMap‖ ≤ E)
    (hGinorm : ∀ x, ‖(G x).symm.toContinuousLinearMap‖ ≤ E)
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (index : ι → X) (u : ι → Packet) (hu : ∀ i, ‖u i‖ ≤ inputCap)
    (p : 𝓢(V, ℂ)) (K : Set V) (hK : IsCompact K) (hp : ∀ ξ ∉ K, p ξ = 0)
    (hcapSnapshot : ∀ i, ‖affineAnnularVelocity p
      (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))‖ ≤ cap) :
    let original (i : ι) := affineAnnularVelocity p
      (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))
    let raised (i : ι) := affineRaisedPacket (G (index i)) (original i)
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
    ∃ centers : Finset Packet, ∃ envelope : Submodule ℝ Packet, FiniteDimensional ℝ envelope ∧
      envelope ≤ packetFourierBand K ∧
      (∀ u ∈ envelope, ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (u : V → C³)) ∧
      (∀ s : ℝ, ∃ Cₛ ≥ (0 : ℝ), ∃ Bₛ : Packet →L[ℝ] Packet, ‖Bₛ‖ ≤ Cₛ ∧
        ∀ u ∈ envelope, RepresentsFourierSobolev s u (Bₛ u)) ∧
      (∀ z ∈ centers, z ∈ annularSolenoidalPacketClass p ∧
        (∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 z : Packet) ξ = 0)) ∧
      (∀ z ∈ Submodule.span ℝ (↑centers : Set Packet),
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z = z) ∧
      let W := Submodule.span ℝ (↑centers : Set Packet)
      letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
      let gap := min (SMax / 4) (dMin / (8 * C * (cap + 1) ^ 2))
      ∀ (a b : ℝ), a ≤ b → b - a ≤ SMax →
      ∀ (which : ℝ → ι) (B : ℝ → Packet →L[ℝ] Packet →L[ℝ] F),
        (∀ t ∈ Icc a b, ‖B t‖ ≤ C) →
        IntervalIntegrable (fun t => B t (original (which t)) (original (which t))) volume a b →
        IntervalIntegrable (fun t =>
          let j := which t
          let projected := affineLoweredPacket (G (index j)) (W.starProjection (raised j))
          B t projected projected) volume a b →
        2 * dMin ≤ ‖∫ t in a..b, B t (original (which t)) (original (which t))‖ →
        ∃ t ∈ Icc a (b - gap), ∃ φ : Packet, φ ∈ envelope ∧ ‖φ‖ = 1 ∧
          affinePhysicalLeray (G (index (which t))) φ = φ ∧
          0 < ⟪original (which t), φ⟫_ℝ ∧
          2 * dMin ≤ ⟪original (which t), φ⟫_ℝ / 8 ∧
          max 0 (Real.log (frontier / ⟪original (which t), φ⟫_ℝ)) / decay ≤ SMax := by
  intro original raised
  obtain ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, hregenerate⟩ :=
    exists_halfParent_regeneration_bounds hC hdecay hfrontier hdInitial hSInitial
  obtain ⟨centers, envelope, hfinite, hband, hcenters, hsol, hparent⟩ :=
    exists_bandlimitedEnvelope_metric_parents_for_transported_bundles (F := F)
      A hdet hA G hG hGi hE hinputCap hcap hSMax hdMin.1 hC hGnorm hGinorm m ψ hψ index u hu p K hp hcapSnapshot
  obtain ⟨hsmooth, hsobolev⟩ := bandlimited_envelope_regularity hK envelope hband
  refine ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, centers, envelope, hfinite,
    hband, hsmooth, hsobolev, hcenters, hsol, ?_⟩
  dsimp only
  intro a b hab hwidth which B hB hfull hprojected hcharge
  obtain ⟨t, ht, φ, hφmem, hφnorm, hφsol, hsize⟩ :=
    hparent a b hab hwidth which B hB hfull hprojected hcharge
  obtain ⟨hpositive, hfloor, hwindow⟩ :=
    hregenerate dMin SMax ⟪original (which t), φ⟫_ℝ le_rfl hSMax le_rfl hsize
  exact ⟨t, ht, φ, hφmem, hφnorm, hφsol, hpositive, hfloor, hwindow⟩

end NavierStokes
