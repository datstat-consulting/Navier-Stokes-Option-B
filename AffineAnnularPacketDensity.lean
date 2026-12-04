import AffineTransportedAntiWickFinitePackets
import AffineAnnularTransport

/-!
# Smooth packets for the fixed annular multiplier

The annular multiplier applied to Schwartz fields is dense in its range.
This gives a common smooth, frequency-localized packet class for the
transported snapshots. A solenoidal packet constraint is separate.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "Field" => 𝓢(V, C³)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- The fixed annular multiplier as a real-linear map on velocity packets. -/
noncomputable def affineAnnularVelocityRealCLM (p : 𝓢(V, ℂ)) : Packet →L[ℝ] Packet :=
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.restrictScalars ℝ
  T.symm.toContinuousLinearMap.comp ((schwartzCutoffL2CLM p).restrictScalars ℝ |>.comp T.toContinuousLinearMap)

@[simp]
theorem affineAnnularVelocityRealCLM_apply (p : 𝓢(V, ℂ)) (u : Packet) :
    affineAnnularVelocityRealCLM p u = affineAnnularVelocity p u := rfl

/-- Smooth packet outputs obtained by applying the fixed annular cutoff. -/
noncomputable def annularSchwartzPacketClass (p : 𝓢(V, ℂ)) : Set Packet :=
  range fun f : Field => (schwartzAnnularCutoff p f).toLp 2 volume

/-- Every output of the annular multiplier is approximated by its
    Schwartz packet outputs. -/
theorem affineAnnularVelocity_mem_closure_annularSchwartzPacketClass
    (p : 𝓢(V, ℂ)) (u : Packet) :
    affineAnnularVelocity p u ∈ closure (annularSchwartzPacketClass p) := by
  let S : Field →L[ℝ] Packet := SchwartzMap.toLpCLM ℝ C³ 2 volume
  have hS : DenseRange S := SchwartzMap.denseRange_toLpCLM (by simp)
  have hclosed : IsClosed {v : Packet | affineAnnularVelocity p v ∈ closure (annularSchwartzPacketClass p)} :=
    isClosed_closure.preimage (continuous_affineAnnularVelocity p)
  have hsub : range S ⊆ {v : Packet | affineAnnularVelocity p v ∈ closure (annularSchwartzPacketClass p)} := by
    rintro _ ⟨f, rfl⟩
    apply subset_closure
    exact ⟨f, schwartzAnnularCutoff_toLp p f⟩
  exact closure_minimal hsub hclosed (hS u)

/-- A smooth packet produced by the annular cutoff has no Fourier
    component outside the support of its cutoff symbol. -/
theorem fourier_schwartzAnnularCutoff_eq_zero_off_band
    (p : 𝓢(V, ℂ)) (K : Set V) (hp : ∀ ξ ∉ K, p ξ = 0) (f : Field) :
    ∀ ξ ∉ K, (𝓕 (schwartzAnnularCutoff p f) : Field) ξ = 0 := by
  intro ξ hξ
  unfold schwartzAnnularCutoff
  rw [FourierInvPair.fourier_fourierInv_eq]
  change (SchwartzMap.smulLeftCLM C³ (⇑p) (𝓕 f)) ξ = 0
  rw [SchwartzMap.smulLeftCLM_apply_apply p.hasTemperateGrowth, hp ξ hξ, zero_smul]

/-- The full transported snapshots admit one finite space of smooth
    packets in the prescribed Fourier band, without a separate density
    premise for that packet class. -/
theorem exists_smooth_annular_packet_projection_of_transported_snapshots {X ι : Type*}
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
    ∃ centers : Finset Packet,
      (∀ z ∈ centers, ∃ f : Field, z = f.toLp 2 volume ∧ ∀ ξ ∉ K, (𝓕 f : Field) ξ = 0) ∧
      let W := Submodule.span ℝ (↑centers : Set Packet)
      letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
      ∀ i, let f := affineAnnularVelocity p (transportedAffineProjectedShortTimeAntiWick
        (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))
      ‖f - W.starProjection f‖ < ε := by
  let P := affineAnnularVelocityRealCLM p
  let D := annularSchwartzPacketClass p
  have hpacket (i : ι) : P (transportedAffineProjectedShortTimeAntiWick
      (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i)) ∈ closure D :=
    affineAnnularVelocity_mem_closure_annularSchwartzPacketClass p _
  obtain ⟨centers, hcenters, happrox⟩ :=
    exists_finite_packet_projection_of_transportedAntiWick_snapshots A hdet hA G hG hGi
      hE hcap hε hGnorm hGinorm m ψ hψ index u hu P D hpacket
  refine ⟨centers, ?_, ?_⟩
  · intro z hz
    obtain ⟨f, hf⟩ := hcenters z hz
    refine ⟨schwartzAnnularCutoff p f, hf.symm, ?_⟩
    exact fourier_schwartzAnnularCutoff_eq_zero_off_band p K hp f
  · exact happrox

end NavierStokes
