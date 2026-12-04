import AffineAnnularPacketDensity
import AffineMetricSolenoidalPackets
import AffineRaisedCompactPackets

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "Field" => 𝓢(V, C³)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

/-- The physical affine Leray map is idempotent. -/
theorem affinePhysicalLeray_idempotent (D : C³ ≃L[ℂ] C³) (u : Packet) :
    affinePhysicalLeray D (affinePhysicalLeray D u) = affinePhysicalLeray D u := by
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affinePhysicalLeray D (affinePhysicalLeray D u)) : Packet) =
    𝓕 (affinePhysicalLeray D u)
  rw [fourier_affinePhysicalLeray, fourier_affinePhysicalLeray, affineBesselLerayCoordinate_idempotent]

/-- A spatially constant inverse metric commutes with the fixed
    scalar annular Fourier multiplier. -/
theorem affineRaisedPacket_affineAnnularVelocity (D : C³ ≃L[ℂ] C³)
    (p : 𝓢(V, ℂ)) (u : Packet) :
    affineRaisedPacket D (affineAnnularVelocity p u) =
      affineAnnularVelocity p (affineRaisedPacket D u) := by
  let R := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
  let v : Packet := 𝓕 u
  have hAnn (w : Packet) : (𝓕 (affineAnnularVelocity p w) : Packet) = schwartzCutoffL2 p (𝓕 w) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  have hRaise (w : Packet) : (𝓕 (affineRaisedPacket D w) : Packet) = R.compLpL 2 volume (𝓕 w) :=
    fourier_compLpL R w
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affineRaisedPacket D (affineAnnularVelocity p u)) : Packet) =
    𝓕 (affineAnnularVelocity p (affineRaisedPacket D u))
  rw [hRaise, hAnn, hAnn, hRaise]
  apply Lp.ext
  filter_upwards [R.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) (schwartzCutoffL2 p v),
    coeFn_schwartzCutoffL2 p v, coeFn_schwartzCutoffL2 p (R.compLpL 2 volume v),
    R.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) v] with ξ h₁ h₂ h₃ h₄
  change (R.compLpL 2 volume (schwartzCutoffL2 p v)) ξ =
    schwartzCutoffL2 p (R.compLpL 2 volume v) ξ
  rw [h₁, h₂, h₃, h₄, map_smul]

/-- Euclidean-Leray projections of smooth annular packet inputs. -/
noncomputable def annularSolenoidalPacketClass (p : 𝓢(V, ℂ)) : Set Packet :=
  affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) '' annularSchwartzPacketClass p

theorem annularSolenoidalPacketClass_solenoidal (p : 𝓢(V, ℂ)) {w : Packet}
    (hw : w ∈ annularSolenoidalPacketClass p) :
    affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) w = w := by
  obtain ⟨v, _, rfl⟩ := hw
  exact affinePhysicalLeray_idempotent _ _

/-- Applying Euclidean Leray does not enlarge the Fourier band of the
    smooth annular input. -/
theorem annularSolenoidalPacketClass_fourier_eq_zero_off_band
    (p : 𝓢(V, ℂ)) (K : Set V) (hp : ∀ ξ ∉ K, p ξ = 0) {w : Packet}
    (hw : w ∈ annularSolenoidalPacketClass p) :
    ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 w : Packet) ξ = 0 := by
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨f, rfl⟩ := hv
  have hF : (𝓕 ((schwartzAnnularCutoff p f).toLp 2 volume) : Packet) =
      ((𝓕 (schwartzAnnularCutoff p f) : Field).toLp 2 volume) := by
    rw [SchwartzMap.toLp_fourier_eq]
  rw [fourier_affinePhysicalLeray, hF]
  filter_upwards [coeFn_affineBesselLerayCoordinate (ContinuousLinearEquiv.refl ℂ C³)
      ((𝓕 (schwartzAnnularCutoff p f) : Field).toLp 2 volume),
    (𝓕 (schwartzAnnularCutoff p f) : Field).coeFn_toLp 2 volume] with ξ h₁ h₂ hξ
  rw [h₁, h₂, fourier_schwartzAnnularCutoff_eq_zero_off_band p K hp f ξ hξ, map_zero]

/-- The metric-raised transported snapshot is approximated by ordinary
    solenoidal packets generated from smooth annular inputs. -/
theorem affineRaised_annularTransportedSnapshot_mem_closure_solenoidalPackets
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (p : 𝓢(V, ℂ)) (u : Packet) :
    affineRaisedPacket D (affineAnnularVelocity p
      (transportedAffineProjectedShortTimeAntiWick A hdet D m ψ hψ u)) ∈
        closure (annularSolenoidalPacketClass p) := by
  let y := affineRaisedPacket D (affineAnnularVelocity p
    (transportedAffineProjectedShortTimeAntiWick A hdet D m ψ hψ u))
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  have hy : y ∈ closure (annularSchwartzPacketClass p) := by
    rw [show y = affineAnnularVelocity p (affineRaisedPacket D
      (transportedAffineProjectedShortTimeAntiWick A hdet D m ψ hψ u)) from
        affineRaisedPacket_affineAnnularVelocity D p _]
    exact affineAnnularVelocity_mem_closure_annularSchwartzPacketClass p _
  have hclosed : IsClosed {v : Packet | L v ∈ closure (annularSolenoidalPacketClass p)} :=
    isClosed_closure.preimage L.continuous
  have hsub : annularSchwartzPacketClass p ⊆
      {v : Packet | L v ∈ closure (annularSolenoidalPacketClass p)} := by
    intro v hv
    exact subset_closure ⟨v, hv, rfl⟩
  have h := closure_minimal hsub hclosed hy
  have hsol : L y = y :=
    affineRaised_annularTransportedSnapshot_is_euclidean_solenoidal A hdet D m ψ hψ p u
  change L y ∈ closure (annularSolenoidalPacketClass p) at h
  rw [hsol] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- A single finite space of ordinary solenoidal, band-limited packets
    approximates all inverse-metric-raised snapshots. Its generators are
    Leray projections of smooth annular packets. -/
theorem exists_finite_annularSolenoidal_projection_of_raisedSnapshots {X ι : Type*}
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
    let raised (i : ι) := affineRaisedPacket (G (index i)) (affineAnnularVelocity p
      (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i)))
    ∃ centers : Finset Packet,
      (∀ z ∈ centers, z ∈ annularSolenoidalPacketClass p ∧
        (∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 z : Packet) ξ = 0)) ∧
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
  let D := annularSolenoidalPacketClass p
  have hD : closure (range raised) ⊆ closure D :=
    closure_minimal (by
      rintro _ ⟨i, rfl⟩
      exact affineRaised_annularTransportedSnapshot_mem_closure_solenoidalPackets
        (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ p (u i)) isClosed_closure
  obtain ⟨centers, hcenters, happrox⟩ :=
    exists_finite_packet_projection_of_compact (closure (range raised)) D hcompact hD hε
  refine ⟨centers, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨hcenters z hz, annularSolenoidalPacketClass_fourier_eq_zero_off_band p K hp (hcenters z hz)⟩
  · let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let S : Submodule ℝ Packet := (L.toLinearMap - LinearMap.id).ker
    have hsub : (↑centers : Set Packet) ⊆ S := by
      intro z hz
      change L z - z = 0
      rw [annularSolenoidalPacketClass_solenoidal p (hcenters z (Finset.mem_coe.mp hz)), sub_self]
    have hspan : Submodule.span ℝ (↑centers : Set Packet) ≤ S := Submodule.span_le.mpr hsub
    intro z hz
    have hz' := hspan hz
    change L z - z = 0 at hz'
    exact sub_eq_zero.mp hz'
  · dsimp only
    intro i
    exact happrox (raised i) (subset_closure (mem_range_self i))

end NavierStokes
