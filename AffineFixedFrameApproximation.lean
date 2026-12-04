import AffineRaisedFrameApproximation
import AffineFixedMatrixEnvelope

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxHeartbeats 4000000 in
/-- The framewise lowered approximants all lie in one fixed
    finite-dimensional packet envelope. -/
theorem exists_fixedEnvelope_lowered_solenoidal_approximation {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X]
    (A : X → V ≃L[ℝ] V) (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (G : X → C³ ≃L[ℂ] C³)
    (hG : Continuous fun x => (G x).toContinuousLinearMap)
    (hGi : Continuous fun x => (G x).symm.toContinuousLinearMap)
    {E cap ε : ℝ} (hE : 0 ≤ E) (hcap : 0 ≤ cap) (hε : 0 < ε)
    (hGnorm : ∀ x, ‖(G x).toContinuousLinearMap‖ ≤ E)
    (hGinorm : ∀ x, ‖(G x).symm.toContinuousLinearMap‖ ≤ E)
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (index : ι → X) (u : ι → Packet) (hu : ∀ i, ‖u i‖ ≤ cap)
    (p : 𝓢(V, ℂ)) (K : Set V) (hp : ∀ ξ ∉ K, p ξ = 0) :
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
      ∀ i, affineLoweredPacket (G (index i)) (W.starProjection (raised i)) ∈ envelope ∧
        ‖original i - affineLoweredPacket (G (index i)) (W.starProjection (raised i))‖ < ε := by
  intro original raised
  obtain ⟨centers, hcenters, hsol, happrox⟩ :=
    exists_framewise_lowered_solenoidal_approximation A hdet hA G hG hGi
      hE hcap hε hGnorm hGinorm m ψ hψ index u hu p K hp
  obtain ⟨envelope, hfinite, hcover⟩ := exists_fixedFiniteDimensional_lowering_envelope centers
  refine ⟨centers, envelope, hfinite, hcenters, hsol, ?_⟩
  dsimp only
  intro i
  let W := Submodule.span ℝ (↑centers : Set Packet)
  letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
  exact ⟨hcover (G (index i)) (W.starProjection (raised i)) (W.starProjection_apply_mem (raised i)), happrox i⟩

end NavierStokes
