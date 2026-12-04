import AffineAnnularPacketDensity
import AffineMetricSolenoidalPackets

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

/-- Raising by a continuously varying inverse metric is jointly
    continuous in the frame and the packet. -/
theorem continuous_affineRaisedPacket {X : Type*} [TopologicalSpace X]
    {G : X → C³ ≃L[ℂ] C³} (hG : Continuous fun x => (G x).toContinuousLinearMap)
    {u : X → Packet} (hu : Continuous u) :
    Continuous fun x => affineRaisedPacket (G x) (u x) := by
  have hM : Continuous fun x => (G x).toContinuousLinearMap.adjoint.comp (G x).toContinuousLinearMap :=
    (ContinuousLinearMap.adjoint.continuous.comp hG).clm_comp hG
  exact ((continuous_affineCoefficientLpLift (F := C³)).comp hM).clm_apply hu

set_option maxHeartbeats 4000000 in
/-- One finite-dimensional Euclidean-solenoidal space approximates all
    inverse-metric-raised snapshots. Its centers are actual raised
    snapshots; no common solenoidal subspace in one-form coordinates is
    asserted. -/
theorem exists_finite_solenoidal_projection_of_raisedSnapshots {X ι : Type*}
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
    (index : ι → X) (u : ι → Packet) (hu : ∀ i, ‖u i‖ ≤ cap) (p : 𝓢(V, ℂ)) :
    let raised (i : ι) := affineRaisedPacket (G (index i)) (affineAnnularVelocity p
      (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i)))
    ∃ centers : Finset Packet,
      (∀ z ∈ centers, ∃ i, z = raised i) ∧
      (∀ z ∈ Submodule.span ℝ (↑centers : Set Packet),
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z = z) ∧
      let W := Submodule.span ℝ (↑centers : Set Packet)
      letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
      ∀ i, ‖raised i - W.starProjection (raised i)‖ < ε := by
  intro raised
  let original (i : ι) := affineAnnularVelocity p
    (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))
  have hY : IsCompact (closure (range original)) := by
    simpa only [original, affineAnnularVelocityRealCLM_apply] using
      isCompact_closure_transportedAffineProjectedAntiWick A hdet hA G hG hGi hE hcap
        hGnorm hGinorm m ψ hψ index u hu (affineAnnularVelocityRealCLM p)
  let lift (z : X × Packet) := affineRaisedPacket (G z.1) z.2
  have hlift : Continuous lift :=
    continuous_affineRaisedPacket (hG.comp continuous_fst) continuous_snd
  have hcompact : IsCompact (closure (range raised)) := by
    have hproduct := (isCompact_univ.prod hY).image hlift
    apply hproduct.closure_of_subset
    rintro _ ⟨i, rfl⟩
    exact ⟨(index i, original i), ⟨mem_univ _, subset_closure (mem_range_self i)⟩, rfl⟩
  let D : Set Packet := range raised
  obtain ⟨centers, hcenters, happrox⟩ :=
    exists_finite_packet_projection_of_compact (closure (range raised)) D hcompact (Subset.rfl) hε
  have hsol (z : Packet) (hz : z ∈ centers) :
      affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z = z := by
    obtain ⟨i, rfl⟩ := hcenters z hz
    exact affineRaised_annularTransportedSnapshot_is_euclidean_solenoidal
      (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ p (u i)
  refine ⟨centers, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := hcenters z hz
    exact ⟨i, hi.symm⟩
  · let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let S : Submodule ℝ Packet := (L.toLinearMap - LinearMap.id).ker
    have hsub : (↑centers : Set Packet) ⊆ S := by
      intro z hz
      change L z - z = 0
      rw [hsol z (Finset.mem_coe.mp hz), sub_self]
    have hspan : Submodule.span ℝ (↑centers : Set Packet) ≤ S := Submodule.span_le.mpr hsub
    intro z hz
    have hz' := hspan hz
    change L z - z = 0 at hz'
    exact sub_eq_zero.mp hz'
  · dsimp only
    intro i
    exact happrox (raised i) (subset_closure (mem_range_self i))

end NavierStokes
