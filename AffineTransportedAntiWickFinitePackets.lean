import AffineTransportedAntiWickCompactSnapshots
import CompactFinitePacketProjection

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

/-- One finite packet space approximates the co-moving, Leray-sandwiched
    snapshots at the fixed anti-Wick stage. -/
theorem exists_finite_packet_projection_of_transportedAntiWick_snapshots {X ι : Type*}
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
    (P : Packet →L[ℝ] Packet) (D : Set Packet)
    (hpacket : ∀ i, P (transportedAffineProjectedShortTimeAntiWick
      (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i)) ∈ closure D) :
    ∃ centers : Finset Packet, (∀ z ∈ centers, z ∈ D) ∧
      let W := Submodule.span ℝ (↑centers : Set Packet)
      letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
      ∀ i, let f := P (transportedAffineProjectedShortTimeAntiWick
        (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))
      ‖f - W.starProjection f‖ < ε := by
  let f (i : ι) := P (transportedAffineProjectedShortTimeAntiWick
    (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))
  have hK : IsCompact (closure (range f)) :=
    isCompact_closure_transportedAffineProjectedAntiWick A hdet hA G hG hGi hE hcap
      hGnorm hGinorm m ψ hψ index u hu P
  have hD : closure (range f) ⊆ closure D :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact hpacket i) isClosed_closure
  obtain ⟨centers, hcenters, happrox⟩ :=
    exists_finite_packet_projection_of_compact (closure (range f)) D hK hD hε
  refine ⟨centers, hcenters, ?_⟩
  dsimp only
  intro i
  exact happrox (f i) (subset_closure (mem_range_self i))

end NavierStokes
