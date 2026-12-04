import AffineVectorAntiWickCompactSnapshots
import CompactFinitePacketProjection

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

/-- At one anti-Wick stage, a single finite packet space uniformly
    approximates all projected velocity snapshots in the family. -/
theorem exists_finite_packet_projection_of_affineAntiWick_snapshots {ι : Type*}
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (A : ι → V ≃L[ℝ] V) (m : ℕ) (u : ι → Packet) (P : Packet →L[ℝ] Packet)
    (D : Set Packet) {B C ε : ℝ}
    (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ B)
    (hA : ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ C)
    (hAi : ∀ i, ‖(A i).symm.toContinuousLinearMap‖ ≤ C) (hε : 0 < ε)
    (hpacket : ∀ i, P (vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
      (measurable_affineExpandingAntiWickMask (A i) m)
      (abs_affineExpandingAntiWickMask_le (A i) m) (u i)) ∈ closure D) :
    ∃ centers : Finset Packet, (∀ z ∈ centers, z ∈ D) ∧
      let W := Submodule.span ℝ (↑centers : Set Packet)
      letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
      ∀ i, let f := P (vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
        (measurable_affineExpandingAntiWickMask (A i) m)
        (abs_affineExpandingAntiWickMask_le (A i) m) (u i))
      ‖f - W.starProjection f‖ < ε := by
  let f (i : ι) := P (vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
    (measurable_affineExpandingAntiWickMask (A i) m)
    (abs_affineExpandingAntiWickMask_le (A i) m) (u i))
  have hK : IsCompact (closure (range f)) :=
    isCompact_closure_projectedVectorAffineExpandingAntiWick ψ hψ A m u P hC hu hA hAi
  have hD : closure (range f) ⊆ closure D :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact hpacket i) isClosed_closure
  obtain ⟨centers, hcenters, happrox⟩ :=
    exists_finite_packet_projection_of_compact (closure (range f)) D hK hD hε
  refine ⟨centers, hcenters, ?_⟩
  dsimp only
  intro i
  exact happrox (f i) (subset_closure (mem_range_self i))

end NavierStokes
